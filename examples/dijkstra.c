// c2lean example: Dijkstra shortest paths, adjacency matrix.
// The vertex count V is a RUNTIME parameter; the caller must keep the
// three arrays inside the caller region: 4*V*V + 8*V < 1024 (V <= 15).
// Adapted for the verified subset: int instead of bool, no printf,
// flattened graph array (graph[u*V+v], 0 = no edge).

int minDistance(int dist[], int sptSet[], int V) {
    int min = 2147483647, min_index = 0;
    for (int v = 0; v < V; v++)
        if (sptSet[v] == 0 && dist[v] <= min)
            min = dist[v], min_index = v;
    return min_index;
}

//@ using Specs.Dijkstra;

//@ semantics Safe32;
//@ requires valid c:graph (4 * c:V * c:V) && valid c:dist (4 * c:V) && valid c:sptSet (4 * c:V);
//@ requires Prop Dijkstra.dij_pre c:V c:src c:graph c:dist c:sptSet m₀;
//@ ensures Prop Dijkstra.dij_post c:V c:dist m₀ cur;
void dijkstra(int graph[], int dist[], int sptSet[], int src, int V) {
    for (int i = 0; i < V; i++) {
        dist[i] = 2147483647;
        sptSet[i] = 0;
    }
    dist[src] = 0;
    for (int count = 0; count < V - 1; count++) {
        int u = minDistance(dist, sptSet, V);
        sptSet[u] = 1;
        for (int v = 0; v < V; v++)
            if (sptSet[v] == 0 && graph[u * V + v] != 0 &&
                dist[u] != 2147483647 &&
                dist[u] + graph[u * V + v] < dist[v])
                dist[v] = dist[u] + graph[u * V + v];
    }
}
