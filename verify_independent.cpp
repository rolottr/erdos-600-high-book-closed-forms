// Independent portable C++17 verifier for Erdős Problem #600:
// Direct triple-loop triangle counting on primal graphs G = K_n \ H
// across Theorems 1, 2 (s=3), 3 (s=4), and 4 (s=5), plus negative controls.
#include <iostream>
#include <utility>
#include <vector>

using namespace std;

bool check_primal(int n, const vector<pair<int,int>>& h_edges, int max_k, int expected_h_edges) {
    if ((int)h_edges.size() != expected_h_edges) {
        cerr << "Edge count mismatch at n=" << n << "\n";
        return false;
    }
    vector<vector<int>> G(n, vector<int>(n, 1));
    for (int i = 0; i < n; i++) G[i][i] = 0;
    for (auto [u, v] : h_edges) {
        if (u < 0 || u >= n || v < 0 || v >= n || u == v || G[u][v] == 0) {
            cerr << "Invalid/duplicate complement edge\n";
            return false;
        }
        G[u][v] = G[v][u] = 0;
    }
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            if (!G[u][v]) continue;
            int tris = 0;
            for (int w = 0; w < n; w++) {
                if (w != u && w != v && G[u][w] && G[v][w]) tris++;
            }
            if (tris < 1 || tris > max_k) {
                return false;
            }
        }
    }
    return true;
}

void add_clique(vector<pair<int,int>>& e, int off, int sz) {
    for (int i = 0; i < sz; i++)
        for (int j = i + 1; j < sz; j++)
            e.push_back({off + i, off + j});
}

int main() {
    vector<pair<int,int>> H8 = {{0,1},{1,2},{2,3},{0,3},{0,4},{4,5},{5,2},{1,6},{6,7},{7,3}};
    vector<pair<int,int>> J7 = {{0,1},{0,4},{0,5},{1,4},{1,5},{2,3},{2,5},{2,6},{3,4},{3,6},{4,6}};
    vector<pair<int,int>> J13 = {
        {0,1},{0,2},{0,3},{0,4},{1,3},{1,7},{2,6},{2,10},{3,7},{4,5},{4,11},
        {5,6},{5,8},{6,8},{7,9},{8,9},{9,12},{10,11},{10,12},{11,12}
    };
    vector<pair<int,int>> PET;
    for (int i = 0; i < 5; i++) {
        PET.push_back({i, (i + 1) % 5});
        PET.push_back({i, 5 + i});
        PET.push_back({5 + i, 5 + (i + 2) % 5});
    }

    // Theorem 2 (s=3): n = 7..45
    for (int n = 7; n <= 45; n++) {
        vector<pair<int,int>> h = {{0, 1}};
        for (int i = 0; i < n - 2; i++) h.push_back({2 + i, 2 + (i + 1) % (n - 2)});
        if (!check_primal(n, h, n - 5, n - 1)) { cerr << "FAIL s=3 n=" << n << "\n"; return 10; }
    }
    cout << "PASS: Theorem 2 (s=3) verified for n=7..45.\n";

    // Theorem 3 (s=4): n = 8..45
    for (int n = 8; n <= 45; n++) {
        vector<pair<int,int>> h;
        int exp_e = (n % 3 == 0) ? n : (n + 2);
        int off = 0;
        if (n % 3 == 1) { add_clique(h, 0, 4); off = 4; }
        else if (n % 3 == 2) { h = H8; off = 8; }
        for (; off < n; off += 3) add_clique(h, off, 3);
        if (!check_primal(n, h, n - 6, exp_e)) { cerr << "FAIL s=4 n=" << n << "\n"; return 10; }
    }
    cout << "PASS: Theorem 3 (s=4) verified for n=8..45.\n";

    // Theorem 4 (s=5): n = 10..45, n != 12
    for (int n = 10; n <= 45; n++) {
        if (n == 12) continue;
        vector<pair<int,int>> h;
        add_clique(h, 0, 3);
        int rem = n - 3, off = 3;
        if (rem % 4 == 2) { for (auto [u,v] : PET) h.push_back({3+u, 3+v}); off = 13; }
        else if (rem % 4 == 3) { for (auto [u,v] : J7) h.push_back({3+u, 3+v}); off = 10; }
        else if (rem % 4 == 1) { for (auto [u,v] : J13) h.push_back({3+u, 3+v}); off = 16; }
        for (; off < n; off += 4) add_clique(h, off, 4);
        int exp_e = (3 * (n - 1) + 1) / 2;
        if (!check_primal(n, h, n - 7, exp_e)) { cerr << "FAIL s=5 n=" << n << "\n"; return 10; }
    }
    cout << "PASS: Theorem 4 (s=5) verified for n=10..45 (n!=12).\n";

    // Negative control: H_8* U K_3 minus 1 edge must fail k=5 on n=11
    vector<pair<int,int>> hbad = H8;
    add_clique(hbad, 8, 3);
    hbad.pop_back();
    if (check_primal(11, hbad, 5, 12)) { cerr << "FAIL negative control!\n"; return 10; }
    cout << "PASS: Negative control rejected.\n";
    cout << "ALL INDEPENDENT C++17 CHECKS PASSED.\n";
    return 0;
}
