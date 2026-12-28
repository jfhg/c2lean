#!/usr/bin/env python3
"""Regression tests for the pointer IR accepted by c2lean.py.

Run from the repository root with:
    python3 tests/frontend_regression.py

The first case translates the committed pointer example.  The second uses
hand-written LLVM IR so the pointer comparison and a null pointer select are
tested independently of clang's particular optimization choices.
"""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
C2LEAN = ROOT / "c2lean.py"


def translate(source: Path, output: Path, cwd: Path) -> str:
    audit = output.with_name(output.stem + ".Audit.lean")
    fuzz = output.with_name(output.stem + ".Fuzz.lean")
    cmd = [
        sys.executable, str(C2LEAN), str(source), "-o", str(output),
        "--module", "Gen.FrontendRegression",
        "--namespace", "C2Lean.FrontendRegression",
        "--audit", str(audit), "--fuzz", str(fuzz),
    ]
    result = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if result.returncode != 0:
        raise AssertionError(
            f"translation failed for {source}:\n{result.stdout}\n{result.stderr}"
        )
    return output.read_text()


def require(text: str, snippet: str) -> None:
    if snippet not in text:
        raise AssertionError(f"generated Lean is missing: {snippet}")


def main() -> None:
    with tempfile.TemporaryDirectory(prefix="c2lean-frontend-") as td:
        tmp = Path(td)

        # The committed example covers pointer icmp, i1 select, pointer
        # select, and a null pointer in a phi.
        text = translate(ROOT / "examples/ptr.c", tmp / "Ptr.lean", ROOT / "examples")
        for snippet in (
            'Ll.Instr.icmp Rel.ult "7"',
            'Ll.Instr.select "8"',
            'Ll.Instr.select "17"',
            'Ll.Instr.phi "29" [((Ll.Operand.imm 0), "27")',
        ):
            require(text, snippet)

        # Keep this case independent of the C example: LLVM prints the null
        # arm as `ptr null`, which must become the flat model's address zero.
        ir = tmp / "pointer_ir.ll"
        ir.write_text(
            """define i1 @ptr_lt(ptr %a, ptr %b) {
entry:
  %cmp = icmp ult ptr %a, %b
  ret i1 %cmp
}

define ptr @choose(ptr %p, i1 %c) {
entry:
  %result = select i1 %c, ptr %p, ptr null
  ret ptr %result
}
"""
        )
        text = translate(ir, tmp / "PointerIR.lean", ROOT)
        require(text, 'Ll.Instr.icmp Rel.ult "cmp"')
        require(
            text,
            'Ll.Instr.select "result" (Ll.Operand.reg "c") '
            '(Ll.Operand.reg "p") (Ll.Operand.imm 0)',
        )

    print("frontend regression: OK")


if __name__ == "__main__":
    main()
