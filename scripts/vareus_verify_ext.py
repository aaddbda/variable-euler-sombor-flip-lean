#!/usr/bin/env python3
"""Independent 60-digit mpmath verifier for extended VarEUS-Flip DP results (n <= 35)."""
import hashlib
import json
import sys
import mpmath as mp

mp.mp.dps = 60


def eus_w(a, b, lam):
    return mp.sqrt(mp.mpf(a) ** 2 + mp.mpf(b) ** 2 + lam * mp.mpf(a) * mp.mpf(b))


def check_tree(n, edges, expected_k):
    assert len(edges) == n - 1, f"expected {n-1} edges, got {len(edges)}"
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u].add(v)
        adj[v].add(u)
    # BFS connectivity
    seen = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    assert len(seen) == n, f"disconnected: reached {len(seen)}/{n}"
    degs = [len(adj[i]) for i in range(n)]
    assert max(degs) <= 4, f"max degree {max(degs)} > 4"
    leaves = sum(1 for d in degs if d == 1)
    assert leaves == expected_k, f"leaves {leaves} != {expected_k}"
    ec = {}
    for u, v in edges:
        a, b = sorted((degs[u], degs[v]))
        key = f"m{a}{b}"
        ec[key] = ec.get(key, 0) + 1
    return ec


def eval_ec(ec, lam):
    s = mp.mpf(0)
    for k, cnt in ec.items():
        if cnt:
            a, b = int(k[1]), int(k[2])
            s += mp.mpf(cnt) * eus_w(a, b, lam)
    return s


def main():
    path = sys.argv[1]
    raw = open(path, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw)
    print("VarEUS-Flip Extended 60-digit mpmath Verification")
    print(f"Input: {path}")
    print(f"SHA256: {sha}")
    print(f"Range: n in [{data['nmin']}, {data['nmax']}], lambdas={data['lambda_count']}, "
          f"total_pairs={data['total_lambda_pairs_checked']}, "
          f"unique_flip_nk={data['unique_flip_nk_count']}")
    print("-" * 96)

    # Verify closed-form radical lambda_c = (-459 + 24*sqrt(14))/188
    lam_c_exact = (-mp.mpf(459) + mp.mpf(24) * mp.sqrt(14)) / mp.mpf(188)
    d_flip = lambda l: eus_w(2, 4, l) + 2 * eus_w(4, 4, l) - 3 * eus_w(3, 4, l)
    res_exact = d_flip(lam_c_exact)
    assert abs(res_exact) < mp.mpf("1e-55"), f"bad radical residual: {res_exact}"
    print(f"EXACT RADICAL lam_c = (-459 + 24*sqrt(14))/188 = {mp.nstr(lam_c_exact, 40)}")
    print(f"  Residual D_flip(lam_c) = {mp.nstr(res_exact, 10)}")

    # Verify Su transfer inequality switching roots
    a1_fn = lambda l: (3 * (eus_w(4, 4, l) - eus_w(3, 4, l))
                       + (eus_w(2, 4, l) - eus_w(3, 3, l))
                       + (eus_w(1, 2, l) - eus_w(1, 3, l)))
    r_a1 = mp.findroot(a1_fn, mp.mpf("-1.75"))
    f44_34_fn = lambda l: eus_w(4, 4, l) - eus_w(3, 4, l)
    assert abs(f44_34_fn(mp.mpf("-1.75"))) < mp.mpf("1e-58")
    print(f"SU TRANSFER ROOTS:")
    print(f"  f44(lam) - f34(lam) = 0 at exact lam = -7/4 = -1.75")
    print(f"  A1(lam) = 3(f44-f34)+(f24-f33)+(f12-f13) = 0 at lam = {mp.nstr(r_a1, 30)}")
    print(f"  D_flip(1) = {mp.nstr(2 * d_flip(mp.mpf(1)), 30)}")
    print("-" * 96)

    verified = 0
    for rec in data["unique_flip_pairs"]:
        n, k = rec["n"], rec["k"]
        lam = mp.mpf(str(rec["lambda"]))
        ec_lam = check_tree(n, rec["edges_Tlam"], k)
        ec_1 = check_tree(n, rec["edges_T1"], k)
        fl_lam = eval_ec(ec_lam, lam)
        fl_1 = eval_ec(ec_1, lam)
        f1_lam = eval_ec(ec_lam, mp.mpf(1))
        f1_1 = eval_ec(ec_1, mp.mpf(1))
        gap_lam = fl_lam - fl_1
        gap_1 = f1_1 - f1_lam
        assert gap_lam > 0, f"not a flip at lam for ({n},{k}): {gap_lam}"
        assert gap_1 > 0, f"not reversed at 1 for ({n},{k}): {gap_1}"
        # Find exact crossing root for this (ec_lam, ec_1) pair
        diff_fn = lambda l: eval_ec(ec_lam, l) - eval_ec(ec_1, l)
        root = mp.findroot(diff_fn, mp.mpf("-1.965"))
        # Compute net edge-type delta (ec_lam - ec_1)
        keys = sorted(set(ec_lam) | set(ec_1))
        delta = {key: ec_lam.get(key, 0) - ec_1.get(key, 0) for key in keys
                 if ec_lam.get(key, 0) != ec_1.get(key, 0)}
        print(f"OK (n={n:2d}, k={k:2d}) gap_lam={mp.nstr(gap_lam, 10):>12s} "
              f"gap_1={mp.nstr(gap_1, 10):>12s} lam_c={mp.nstr(root, 18)} diff={delta}")
        verified += 1

    print("-" * 96)
    print(f"Verified {verified}/{len(data['unique_flip_pairs'])} unique flipping (n, k) pairs "
          f"at 60-digit mpmath precision.")


if __name__ == "__main__":
    main()
