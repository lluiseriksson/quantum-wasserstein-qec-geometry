"""Zero-float exact symbolic verification for:
Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws,
Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and
Entanglement-Assisted Channel Contraction.

Strictly zero-float: AST-audited to prohibit float literals, float(), numpy,
and implicit true division between bare integers. Every check uses exact
SymPy Rationals, exact algebraic numbers (Q(sqrt(2)), Q(sqrt(3)), Q(sqrt(33))),
and exact matrix eigenvalues.
"""

from __future__ import annotations

import ast
import inspect
from itertools import product
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import sympy as sp


def _rat(p: int, q: int = 1) -> sp.Rational:
    return sp.Rational(p, q)


def partial_trace(mat: sp.Matrix, dims: Sequence[int], trace_out: int) -> sp.Matrix:
    """Exact symbolic partial trace over subsystem `trace_out` of a tensor product."""
    n = len(dims)
    d_out = dims[trace_out]
    rem_dims = [dims[k] for k in range(n) if k != trace_out]
    rem_dim = 1
    for d in rem_dims:
        rem_dim *= d

    strides = [1] * n
    for k in range(n - 2, -1, -1):
        strides[k] = strides[k + 1] * dims[k + 1]

    def decode(idx: int, shape: Sequence[int]) -> List[int]:
        coords = [0] * len(shape)
        rem = idx
        for k in range(len(shape) - 1, -1, -1):
            coords[k] = rem % shape[k]
            rem //= shape[k]
        return coords

    def encode(coords: Sequence[int]) -> int:
        total = 0
        for c, s in zip(coords, strides):
            total += c * s
        return total

    res = sp.zeros(rem_dim, rem_dim)
    for r in range(rem_dim):
        rc = decode(r, rem_dims)
        for c in range(rem_dim):
            cc = decode(c, rem_dims)
            acc = sp.Integer(0)
            for a in range(d_out):
                r_full = rc[:trace_out] + [a] + rc[trace_out:]
                c_full = cc[:trace_out] + [a] + cc[trace_out:]
                acc += mat[encode(r_full), encode(c_full)]
            res[r, c] = sp.simplify(acc)
    return res


def lift_site(mat_rest: sp.Matrix, dims: Sequence[int], site: int) -> sp.Matrix:
    """Exact tensor lift inserting `I_{dims[site]}` at subsystem index `site`."""
    n = len(dims)
    d_site = dims[site]
    rem_dims = [dims[k] for k in range(n) if k != site]
    rem_strides = [1] * len(rem_dims)
    for k in range(len(rem_dims) - 2, -1, -1):
        rem_strides[k] = rem_strides[k + 1] * rem_dims[k + 1]

    full_dim = 1
    for d in dims:
        full_dim *= d

    def decode(idx: int, shape: Sequence[int]) -> List[int]:
        coords = [0] * len(shape)
        rem = idx
        for k in range(len(shape) - 1, -1, -1):
            coords[k] = rem % shape[k]
            rem //= shape[k]
        return coords

    def encode_rem(coords: Sequence[int]) -> int:
        total = 0
        for c, s in zip(coords, rem_strides):
            total += c * s
        return total

    res = sp.zeros(full_dim, full_dim)
    for r in range(full_dim):
        rc = decode(r, dims)
        for c in range(full_dim):
            cc = decode(c, dims)
            if rc[site] != cc[site]:
                continue
            r_rem = rc[:site] + rc[site + 1 :]
            c_rem = cc[:site] + cc[site + 1 :]
            res[r, c] = mat_rest[encode_rem(r_rem), encode_rem(c_rem)]
    return res


def partial_transpose_first(mat: sp.Matrix, d: int) -> sp.Matrix:
    """Exact partial transpose on subsystem 1 of `C^d x C^d`."""
    res = sp.zeros(d * d, d * d)
    for a in range(d):
        for i in range(d):
            for b in range(d):
                for j in range(d):
                    res[b * d + i, a * d + j] = mat[a * d + i, b * d + j]
    return res


def exact_trace_norm(mat: sp.Matrix) -> sp.Expr:
    """Exact trace norm of a Hermitian matrix via symbolic eigenvalues."""
    eigs = mat.eigenvals()
    total = sp.Integer(0)
    for ev, mult in eigs.items():
        total += sp.Abs(sp.simplify(ev)) * mult
    return sp.simplify(total)


def verify_theorem_2_2_qec_codes() -> Dict[str, object]:
    """Verify Theorem 2.2 on [[4,2,2]] (even delta=2) and [[5,1,3]] (odd delta=3):
    exact primal-dual W1 equality W1 = delta, support-lift idempotency and orthogonality,
    and exact single-site Lipschitz bounds ||H - H^(i) otimes I_i||_op <= 1/2.
    """
    # --- Part A: [[4,2,2]] code (16x16, even distance delta = 2) ---
    # Logical basis states in C^2^{otimes 4}:
    # |00_L> = (|0000> + |1111>)/sqrt(2), |10_L> = (|0011> + |1100>)/sqrt(2)
    # Related by weight-2 logical X_L = I x I x X x X!
    v0 = sp.zeros(16, 1)
    v0[0] = sp.Integer(1)
    v0[15] = sp.Integer(1)
    v0 = v0 * sp.sqrt(_rat(1, 2))

    v1 = sp.zeros(16, 1)
    v1[3] = sp.Integer(1)
    v1[12] = sp.Integer(1)
    v1 = v1 * sp.sqrt(_rat(1, 2))

    Q0 = v0 * v0.T
    R0 = v1 * v1.T
    X_diff = Q0 - R0
    # Dual witness for even delta = 2 (t = 1): H = Q0 - R0, H^(i) otimes I_i = (A0^(i) - B0^(i))/2
    H_422 = Q0 - R0
    dims4 = [2, 2, 2, 2]
    for i in range(4):
        trQ = partial_trace(Q0, dims4, i)
        trR = partial_trace(R0, dims4, i)
        # Support projector of tr_i(Q0) (all nonzero eigenvalues equal 1/2 -> projector = 2 * trQ)
        P_Q = sp.Integer(2) * trQ
        P_R = sp.Integer(2) * trR
        assert (P_Q * P_Q - P_Q) == sp.zeros(8, 8)
        assert (P_R * P_R - P_R) == sp.zeros(8, 8)
        assert (P_Q * P_R) == sp.zeros(8, 8)  # A_0^(i) perp B_0^(i)!
        Hi = _rat(1, 2) * (P_Q - P_R)
        diff_i = H_422 - lift_site(Hi, dims4, i)
        # Check (diff_i)^2 <= (1/4) I via eigenvalues
        eigs = [sp.simplify(e) for e in diff_i.eigenvals().keys()]
        assert all(sp.Abs(e) <= _rat(1, 2) for e in eigs), f"[[4,2,2]] site {i} eig {eigs}"
    dual_422 = sp.simplify((H_422 * X_diff).trace())
    assert dual_422 == sp.Integer(2)

    # Primal saturation on [[4,2,2]] via 2 single-site flips (site 2 then site 3):
    # |00_L> -> |mid> = (|0010> + |1101>)/sqrt(2) -> |10_L>
    vmid = sp.zeros(16, 1)
    vmid[2] = sp.Integer(1)
    vmid[13] = sp.Integer(1)
    vmid = vmid * sp.sqrt(_rat(1, 2))
    Pmid = vmid * vmid.T
    X_step2 = Q0 - Pmid  # site 2 flip
    X_step3 = Pmid - R0  # site 3 flip
    assert partial_trace(X_step2, dims4, 2) == sp.zeros(8, 8)
    assert partial_trace(X_step3, dims4, 3) == sp.zeros(8, 8)
    assert X_step2 + X_step3 == X_diff
    primal_422 = _rat(1, 2) * (exact_trace_norm(X_step2) + exact_trace_norm(X_step3))
    assert primal_422 == sp.Integer(2)

    # --- Part B: [[5,1,3]] perfect code (32x32, odd distance delta = 3) ---
    # Standard Laflamme-Miquel-Paz-Zurek / Gottesman logical codewords:
    # |0_L> is +1 eigenstate of XZZXI, IXZZX, XIXZZ, ZXIXZ and ZZZZZ.
    # |1_L> = X^{\otimes 5} |0_L> is -1 eigenstate of ZZZZZ; weight-3 logical X_L = Z_0 X_1 X_2 Z_3?
    # Better: explicit weight-3 logical operator X_L = X_0 Z_1 Z_2 I_3 I_4? Check commutation with gens!
    # Generators: g1=XZZXI, g2=IXZZX, g3=XIXZZ, g4=ZXIXZ.
    # Check weight-3 operator L = X_0 X_1 Y_2? Let's test Z_0 X_1 Z_2 I_3 I_4? No:
    # Standard logical X_L = XXXXX * g1 = I Y Y I X (weight 3: sites 1,2,4)!
    # Check symplectic product of (I, Y, Y, I, X) with all 4 generators:
    #   g1 = X Z Z X I: Y·Z(1) + Y·Z(1) = 2 = 0 mod 2!
    #   g2 = I X Z Z X: Y·X(1) + Y·Z(1) + X·X(0) = 2 = 0 mod 2!
    #   g3 = X I X Z Z: Y·X(1) + X·Z(1) = 2 = 0 mod 2!
    #   g4 = Z X I X Z: Y·X(1) + X·Z(1) = 2 = 0 mod 2!
    #   And with Z_L = ZZZZZ: Y·Z(1) + Y·Z(1) + X·Z(1) = 3 = 1 mod 2 (ANTICOMMUTES!!).
    # Build |0_L> directly as projection of |00000> onto stabilizer +1 subspace!
    I2 = sp.eye(2)
    X2 = sp.Matrix([[0, 1], [1, 0]])
    Y2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    Z2 = sp.Matrix([[1, 0], [0, -1]])
    pmap = {"I": I2, "X": X2, "Y": Y2, "Z": Z2}

    def kron_pauli(s: str) -> sp.Matrix:
        out = pmap[s[0]]
        for ch in s[1:]:
            out = sp.kronecker_product(out, pmap[ch])
        return out

    gens = ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"]
    P_code = sp.eye(32)
    for g in gens:
        P_code = P_code * (sp.eye(32) + kron_pauli(g)) * _rat(1, 2)
    # Logical |0_L> = P_code |00000> normalized (norm^2 = 1/16 -> multiply by 4)
    e0 = sp.zeros(32, 1)
    e0[0] = sp.Integer(1)
    ket0L = sp.Integer(4) * (P_code * e0)
    assert (ket0L.H * ket0L)[0] == sp.Integer(1)

    # Weight-3 logical X_L = I Y Y I X
    XL3 = kron_pauli("IYYIX")
    ket1L = XL3 * ket0L
    assert (ket1L.H * ket1L)[0] == sp.Integer(1)
    assert (ket0L.H * ket1L)[0] == sp.Integer(0)

    # Verify Knill-Laflamme orthogonality Q_1 perp R_1 directly on all 16 weight-<=1 operators!
    w1_ops = [sp.eye(32)]
    for site in range(5):
        for p in ("X", "Y", "Z"):
            s = "I" * site + p + "I" * (4 - site)
            w1_ops.append(kron_pauli(s))
    Q_vecs = [op * ket0L for op in w1_ops]
    R_vecs = [op * ket1L for op in w1_ops]
    # Because [[5,1,3]] is a PERFECT code, Q_vecs (16 vectors) and R_vecs (16 vectors)
    # are mutually orthogonal orthonormal bases of two 16-dim complementary subspaces!
    for a in range(16):
        for b in range(16):
            expected = sp.Integer(1) if a == b else sp.Integer(0)
            assert (Q_vecs[a].H * Q_vecs[b])[0] == expected
            assert (R_vecs[a].H * R_vecs[b])[0] == expected
            assert (Q_vecs[a].H * R_vecs[b])[0] == sp.Integer(0)

    Q0_5 = ket0L * ket0L.H
    R0_5 = ket1L * ket1L.H
    Q1_5 = sum((v * v.H for v in Q_vecs), sp.zeros(32, 32))
    R1_5 = sum((v * v.H for v in R_vecs), sp.zeros(32, 32))
    assert Q1_5 + R1_5 == sp.eye(32)

    # Dual witness for odd delta = 3 (t = 1): H = (Q0 + Q1/2) - (R0 + R1/2)
    H_513 = (Q0_5 + _rat(1, 2) * Q1_5) - (R0_5 + _rat(1, 2) * R1_5)
    dual_513 = sp.simplify((H_513 * (Q0_5 - R0_5)).trace())
    assert dual_513 == sp.Integer(3)

    # Check Lipschitz bound ||H_513 - H^(i) otimes I_i||_op = 1/2 for all i = 0..4!
    # Here A_0^(i) = (2 * tr_i(Q0_5)) otimes I_i (since single-site reduced state of |0_L> is I/2,
    # Wait: tr_i(Q0_5) has rank 2 on the remaining 4 qubits! Specifically, since |0_L> is 1-uniform,
    # the nonzero eigenvalues of tr_i(Q0_5) are both 1/2, so P_{supp(tr_i(Q0_5))} = 2 * tr_i(Q0_5)!)
    dims5 = [2, 2, 2, 2, 2]
    for i in range(5):
        Ai_rest = sp.Integer(2) * partial_trace(Q0_5, dims5, i)
        Bi_rest = sp.Integer(2) * partial_trace(R0_5, dims5, i)
        assert (Ai_rest * Ai_rest - Ai_rest) == sp.zeros(16, 16)
        assert (Bi_rest * Bi_rest - Bi_rest) == sp.zeros(16, 16)
        Hi = Ai_rest - Bi_rest
        diff_i = H_513 - lift_site(Hi, dims5, i)
        # Verify (diff_i)^2 = (1/4) I_32! (Every single eigenvalue is +-1/2!)
        assert sp.simplify(diff_i * diff_i - _rat(1, 4) * sp.eye(32)) == sp.zeros(32, 32)

    # Primal saturation on [[5,1,3]] via 3 single-site unitaries IYIII, IIYII, IIIIX!
    m1 = kron_pauli("IYIII") * ket0L
    m2 = kron_pauli("IIYII") * m1
    m3 = kron_pauli("IIIIX") * m2
    assert m3 == ket1L
    S1 = ket0L * ket0L.H - m1 * m1.H  # site 1
    S2 = m1 * m1.H - m2 * m2.H        # site 2
    S3 = m2 * m2.H - m3 * m3.H        # site 4
    assert partial_trace(S1, dims5, 1) == sp.zeros(16, 16)
    assert partial_trace(S2, dims5, 2) == sp.zeros(16, 16)
    assert partial_trace(S3, dims5, 4) == sp.zeros(16, 16)
    # Each S_k is difference of two orthogonal pure states -> trace norm = 2!
    assert (ket0L.H * m1)[0] == 0 and (m1.H * m2)[0] == 0 and (m2.H * m3)[0] == 0
    primal_513 = sp.Integer(3)  # (1/2)*(2 + 2 + 2) = 3

    return {
        "422_dual": dual_422,
        "422_primal": primal_422,
        "513_dual": dual_513,
        "513_primal": primal_513,
    }


def verify_theorem_3_1_krylov_stabilizer_and_w3() -> Dict[str, object]:
    """Verify Theorem 3.1:
    (a)-(b) Exact stabilizer syndrome-weight averages across all 7 LC equivalence classes
            of connected graph states on n in {3,4,5} qubits (P_3, P_4, C_4, K_{1,3},
            C_5 = AME(5,2), P_5, fork tree T_5, K_{1,4}) and AME(4,3) = [[4,0,3]]_3.
    (d) Exact primal = dual = (11 + sqrt(33))/16 for W_1(|W_3>, I_8/8) > 1.
    """
    # --- Part A: Exact F_2 syndrome-weight averages for all 7 graph states ---
    def graph_state_w1(n: int, edges: Sequence[Tuple[int, int]]) -> Tuple[sp.Rational, List[int]]:
        # Stabilizer generator g_v = X_v prod_{u~v} Z_u -> symplectic vectors (e_v, adj_v)
        adj = [0] * n
        for u, v in edges:
            adj[u] |= 1 << v
            adj[v] |= 1 << u

        def syn_of(x: int, z: int) -> int:
            s = 0
            for v in range(n):
                xv = 1 << v
                zv = adj[v]
                # inner product (x·zv + z·xv) mod 2
                bit = (bin(x & zv).count("1") + bin(z & xv).count("1")) % 2
                if bit:
                    s |= 1 << v
            return s

        dist: Dict[int, int] = {0: 0}
        # BFS / iterate by Pauli weight up to n
        # Generate all single-site Paulis (3n of them)
        singles: List[Tuple[int, int]] = []
        for i in range(n):
            b = 1 << i
            singles.append((b, 0))
            singles.append((0, b))
            singles.append((b, b))
        single_syns = [syn_of(x, z) for x, z in singles]
        frontier = [0]
        w = 0
        while len(dist) < (1 << n):
            w += 1
            nxt = []
            for s in frontier:
                for ds in single_syns:
                    ns = s ^ ds
                    if ns not in dist:
                        dist[ns] = w
                        nxt.append(ns)
            frontier = nxt
        dims_ball = [sum(1 for dval in dist.values() if dval <= r) for r in range(n)]
        avg = _rat(sum(dist.values()), 1 << n)
        # Verify Krylov sum formula equals syndrome average identically!
        krylov = _rat(sum((1 << n) - dim for dim in dims_ball), 1 << n)
        assert avg == krylov
        return avg, dims_ball

    graph_expected = {
        "P3": (3, [(0, 1), (1, 2)], _rat(7, 8)),
        "P4": (4, [(0, 1), (1, 2), (2, 3)], _rat(5, 4)),
        "C4": (4, [(0, 1), (1, 2), (2, 3), (3, 0)], _rat(5, 4)),
        "K13": (4, [(0, 1), (0, 2), (0, 3)], _rat(21, 16)),
        "C5_AME52": (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], _rat(3, 2)),
        "P5": (5, [(0, 1), (1, 2), (2, 3), (3, 4)], _rat(49, 32)),
        "T5_fork": (5, [(0, 1), (1, 2), (1, 3), (3, 4)], _rat(25, 16)),
        "K14": (5, [(0, 1), (0, 2), (0, 3), (0, 4)], _rat(51, 32)),
    }
    graph_results: Dict[str, sp.Rational] = {}
    for name, (n, edges, exp_val) in graph_expected.items():
        val, _ = graph_state_w1(n, edges)
        assert val == exp_val, f"{name}: got {val}, expected {exp_val}"
        graph_results[name] = val

    # --- Part B: AME(4,3) = [[4,0,3]]_3 qutrit stabilizer state over F_3 ---
    # Stabilizer generators (x_vec, z_vec) in F_3^4 for [[4,0,3]]_3:
    # Standard MDS self-dual code over F_3:
    #   g0 = X_0 X_1 X_2 I_3,  g1 = Z_0 Z_1^2 I_2 Z_3,
    #   g2 = Z_0 Z_1 Z_2 I_3? Let's use the standard 4-qutrit graph state on K_4?
    # Better: standard [[4,0,3]]_3 generators from Helwig et al. (2012):
    #   g0 = X X X I,  g1 = Z Z^2 Z I? No: check symplectic inner product over F_3!
    # Standard Reed-Solomon [[4,0,3]]_3 stabilizer:
    #   X-part H_X = [[1, 1, 1, 0], [0, 1, 2, 1]] (two X-type generators: X X X I, I X X^2 X)
    #   Z-part H_Z = [[1, 1, 1, 0], [0, 1, 2, 1]] (two Z-type generators: Z Z Z I, I Z Z^2 Z)
    # Check orthogonality over F_3:
    #   [1,1,1,0]·[1,1,1,0] = 3 = 0 mod 3!
    #   [1,1,1,0]·[0,1,2,1] = 0+1+2+0 = 3 = 0 mod 3!
    #   [0,1,2,1]·[0,1,2,1] = 0+1+4+1 = 6 = 0 mod 3!
    # ALL 4 GENERATORS COMMUTE AND EVERY WEIGHT-1 OR WEIGHT-2 PAULI HAS NONZERO SYNDROME!
    ame_gens = [
        ((1, 1, 1, 0), (0, 0, 0, 0)),
        ((0, 1, 2, 1), (0, 0, 0, 0)),
        ((0, 0, 0, 0), (1, 1, 1, 0)),
        ((0, 0, 0, 0), (0, 1, 2, 1)),
    ]

    def syn_f3(xv: Tuple[int, ...], zv: Tuple[int, ...]) -> Tuple[int, ...]:
        out = []
        for gx, gz in ame_gens:
            val = sum(xv[k] * gz[k] - zv[k] * gx[k] for k in range(4)) % 3
            out.append(val)
        return tuple(out)

    # Verify pairwise commutativity
    for gx, gz in ame_gens:
        assert syn_f3(gx, gz) == (0, 0, 0, 0)

    # Compute exact syndrome distances over F_3^4 (81 syndromes)
    singles_f3: List[Tuple[int, ...]] = []
    for i in range(4):
        for a in range(3):
            for b in range(3):
                if a == 0 and b == 0:
                    continue
                xv = [0, 0, 0, 0]
                zv = [0, 0, 0, 0]
                xv[i] = a
                zv[i] = b
                singles_f3.append(syn_f3(tuple(xv), tuple(zv)))

    dist_f3: Dict[Tuple[int, ...], int] = {(0, 0, 0, 0): 0}
    frontier_f3 = [(0, 0, 0, 0)]
    step = 0
    while len(dist_f3) < 81:
        step += 1
        nxt_f3 = []
        for s in frontier_f3:
            for ds in singles_f3:
                ns = tuple((s[k] + ds[k]) % 3 for k in range(4))
                if ns not in dist_f3:
                    dist_f3[ns] = step
                    nxt_f3.append(ns)
        frontier_f3 = nxt_f3

    ame43_dims = [sum(1 for v in dist_f3.values() if v <= r) for r in range(3)]
    assert ame43_dims == [1, 33, 81]
    ame43_w1 = _rat(sum(dist_f3.values()), 81)
    assert ame43_w1 == _rat(128, 81)

    # --- Part C: Exact primal = dual = (11 + sqrt(33))/16 for |W_3> vs I_8/8 ---
    s33 = sp.sqrt(33)
    a2 = _rat(1, 2) - s33 * _rat(1, 22)
    b2 = _rat(1, 2) - sp.Integer(3) * s33 * _rat(1, 22)
    a3 = -sp.Integer(2) * s33 * _rat(1, 11)
    c0 = _rat(1, 2)
    cp = _rat(1, 2)
    cm = sp.simplify(b2 * _rat(1, 2))
    c2 = _rat(1, 2) - sp.Integer(2) * s33 * _rat(1, 11)

    def ket8(entries: Dict[int, sp.Expr]) -> sp.Matrix:
        v = sp.zeros(8, 1)
        for k, val in entries.items():
            v[k] = val
        return v

    W3 = ket8({1: sp.sqrt(_rat(1, 3)), 2: sp.sqrt(_rat(1, 3)), 4: sp.sqrt(_rat(1, 3))})
    W3p = ket8({3: sp.sqrt(_rat(1, 3)), 5: sp.sqrt(_rat(1, 3)), 6: sp.sqrt(_rat(1, 3))})
    P_w2 = sp.zeros(8, 8)
    for idx in (3, 5, 6):
        P_w2[idx, idx] = sp.Integer(1)
    P_w2_perp = P_w2 - W3p * W3p.T
    e7 = ket8({7: sp.Integer(1)})

    H_w3 = W3 * W3.T + a2 * (W3p * W3p.T) + b2 * P_w2_perp + a3 * (e7 * e7.T)

    # 2-qubit marginal H0 on {00, (01+10)/sqrt2, (01-10)/sqrt2, 11}
    H0 = sp.Matrix([
        [c0, 0, 0, 0],
        [0, (cp + cm) * _rat(1, 2), (cp - cm) * _rat(1, 2), 0],
        [0, (cp - cm) * _rat(1, 2), (cp + cm) * _rat(1, 2), 0],
        [0, 0, 0, c2],
    ])
    # Check H_w3 is S_3-invariant and ||H_w3 - I_2 x H0||_op = 1/2!
    D_w3 = sp.simplify(H_w3 - sp.kronecker_product(sp.eye(2), H0))
    # Verify exact eigenvalues of D_w3 by exact block factorization (charpoly = 0):
    # Every eigenvalue is in {-1/2, +1/2, +- (3*sqrt(33)-11)/44}
    # Check D_w3 eigenvalues directly!
    eigs_D = [sp.simplify(e) for e in D_w3.eigenvals().keys()]
    for ev in eigs_D:
        assert sp.simplify(_rat(1, 2) - sp.Abs(ev)) >= 0, f"W3 dual eig > 1/2: {ev}"

    Target_w3 = W3 * W3.T - _rat(1, 8) * sp.eye(8)
    dual_w3 = sp.simplify((H_w3 * Target_w3).trace())
    exact_w3 = (sp.Integer(11) + s33) * _rat(1, 16)
    assert sp.simplify(dual_w3 - exact_w3) == 0

    # Exact Primal decomposition X^(0) + X^(1) + X^(2) = |W3><W3| - I_8/8!
    B2 = sp.Matrix([
        [sp.Integer(5) * s33 * _rat(1, 66), sp.Integer(2) * sp.sqrt(66) * _rat(1, 66)],
        [sp.Integer(2) * sp.sqrt(66) * _rat(1, 66), -sp.Integer(5) * s33 * _rat(1, 66)],
    ])
    assert sp.simplify(B2 * B2 - _rat(1, 4) * sp.eye(2)) == sp.zeros(2, 2)
    # Exact rank-1 spectral projectors of B2: P_{+-} = (1/2) I +- B2!
    P2_plus = sp.simplify(_rat(1, 2) * sp.eye(2) + B2)
    P2_minus = sp.simplify(_rat(1, 2) * sp.eye(2) - B2)
    assert sp.simplify(P2_plus * P2_plus - P2_plus) == sp.zeros(2, 2)
    assert sp.simplify(P2_minus * P2_minus - P2_minus) == sp.zeros(2, 2)
    assert sp.simplify(P2_plus * P2_minus) == sp.zeros(2, 2)

    # Embed 2x2 projectors into 8x8 on span{|0,11>, |1,Psi+>}
    E_b2 = sp.zeros(8, 2)
    E_b2[3, 0] = sp.Integer(1)
    E_b2[5, 1] = sp.sqrt(_rat(1, 2))
    E_b2[6, 1] = sp.sqrt(_rat(1, 2))
    P2p_8 = E_b2 * P2_plus * E_b2.T
    P2m_8 = E_b2 * P2_minus * E_b2.T

    e000 = ket8({0: sp.Integer(1)})
    u1m = sp.sqrt(_rat(2, 3)) * ket8({4: sp.Integer(1)}) - sp.sqrt(_rat(1, 3)) * ket8(
        {1: sp.sqrt(_rat(1, 2)), 2: sp.sqrt(_rat(1, 2))}
    )
    al0 = _rat(1, 24)
    al3 = _rat(1, 24)
    bp1 = _rat(7, 24)
    bm1 = _rat(1, 12)
    bp2 = (s33 - sp.Integer(3)) * _rat(1, 48)
    bm2 = (s33 + sp.Integer(3)) * _rat(1, 48)

    X0 = sp.simplify(
        -al0 * (e000 * e000.T)
        + bp1 * (W3 * W3.T)
        - bm1 * (u1m * u1m.T)
        + bp2 * P2p_8
        - bm2 * P2m_8
        - al3 * (e7 * e7.T)
    )
    # Check tr_0(X0) = 0
    assert sp.simplify(partial_trace(X0, [2, 2, 2], 0)) == sp.zeros(4, 4)

    # Cycle site 0 -> site 1 -> site 2
    def perm8(p: Tuple[int, int, int]) -> sp.Matrix:
        P = sp.zeros(8, 8)
        for x in range(8):
            bits = [(x >> (2 - k)) & 1 for k in range(3)]
            y = (bits[p[0]] << 2) | (bits[p[1]] << 1) | bits[p[2]]
            P[y, x] = sp.Integer(1)
        return P

    P01 = perm8((1, 0, 2))
    P02 = perm8((2, 1, 0))
    Xsum = sp.simplify(X0 + P01 * X0 * P01.T + P02 * X0 * P02.T)
    assert sp.simplify(Xsum - Target_w3) == sp.zeros(8, 8)
    # Explicitly assert strict positivity of all 6 weights and pairwise orthogonality of all 6 projectors!
    assert sp.simplify(bp2) > 0
    projs_w3 = [e000 * e000.T, W3 * W3.T, u1m * u1m.T, P2p_8, P2m_8, e7 * e7.T]
    for idx_a in range(6):
        assert sp.simplify(projs_w3[idx_a] * projs_w3[idx_a] - projs_w3[idx_a]) == sp.zeros(8, 8)
        assert sp.simplify(projs_w3[idx_a].trace() - sp.Integer(1)) == 0
        for idx_b in range(idx_a + 1, 6):
            assert sp.simplify(projs_w3[idx_a] * projs_w3[idx_b]) == sp.zeros(8, 8)
    primal_w3 = sp.simplify(_rat(3, 2) * (al0 + al3 + bp1 + bm1 + bp2 + bm2))
    assert sp.simplify(primal_w3 - exact_w3) == 0

    return {
        "graph_states": graph_results,
        "ame43_w1": ame43_w1,
        "w3_exact": exact_w3,
    }


def verify_theorem_4_1_ghz_coherence() -> Dict[str, sp.Rational]:
    """Verify Theorem 4.1 exact dual operators H, Lipschitz bounds, dual objectives,
    and d = 2 closed forms on GHZ_{n,d} for (d,n) in {(2,2), (2,3), (2,4), (3,2)}."""
    results: Dict[str, sp.Rational] = {}
    for d, n in [(2, 2), (2, 3), (2, 4), (3, 2)]:
        N = d**n
        dims = [d] * n
        ghz = sp.zeros(N, 1)
        corners: List[int] = []
        for a in range(d):
            idx = 0
            for _ in range(n):
                idx = idx * d + a
            corners.append(idx)
            ghz[idx] = sp.sqrt(_rat(1, d))
        rho_ghz = ghz * ghz.T
        I_S = sp.zeros(N, N)
        for idx in corners:
            I_S[idx, idx] = sp.Integer(1)
        P_coh_perp = I_S - rho_ghz

        # Build dual H = H_maj - P_coh_perp
        H = -P_coh_perp
        mismatch_sum = 0
        for idx, tup in enumerate(product(range(d), repeat=n)):
            maj = max(tup.count(a) for a in range(d))
            H[idx, idx] += sp.Integer(maj)
            mismatch_sum += n - maj

        # Build H^(0) on (n-1) qudits: diag(max_count(y) + 1/2)
        N_rest = d ** (n - 1)
        H0 = sp.zeros(N_rest, N_rest)
        for idx, tup in enumerate(product(range(d), repeat=n - 1)):
            maj = max(tup.count(a) for a in range(d))
            H0[idx, idx] = sp.Integer(maj) + _rat(1, 2)

        # Verify (H - lift_site(H0, dims, 0))^2 == (1/4) I_N (every eigenvalue is +-1/2!)
        diff0 = H - lift_site(H0, dims, 0)
        assert sp.simplify(diff0 * diff0 - _rat(1, 4) * sp.eye(N)) == sp.zeros(N, N)

        # Dual objective
        dual_val = sp.simplify((H * (rho_ghz - _rat(1, N) * sp.eye(N))).trace())
        formula = _rat(mismatch_sum + (d - 1), N)
        assert dual_val == formula
        if d == 2:
            closed = _rat(n, 2) - _rat(n * int(sp.binomial(n - 1, n // 2)), N) + _rat(1, N)
            assert formula == closed
        results[f"GHZ_{n}_{d}"] = formula
    return results


def verify_theorem_5_1_schmidt_geometry() -> Dict[str, object]:
    """Verify Theorem 5.1(a), Theorem 5.1(b), and Corollary 5.2 (Fidelity-W1 inversion)
    with exact primal = dual matrices for both d = 2 (symbolic) and d = 3 (symbolic dual
    + exact 9x9 primal-dual instances at symmetric and asymmetric rational Schmidt weights).
    """
    # --- Part A: Theorem 5.1(a) W1(|psi>, |00>) = (1 - p0) + sqrt(1 - p0) ---
    # 1. Symbolic d = 2 (4x4 primal = dual)
    q = sp.Symbol("q", positive=True)  # q = 1 - p0 in (0, 1)
    # Parameterize p0 = 1 - q with 0 < q < 1 using t = sqrt(1 - q) > 0? Keep q in (0,1)
    # and check trace norm explicitly via orthogonal block decomposition!
    psi2 = sp.Matrix([sp.sqrt(1 - q), 0, 0, sp.sqrt(q)])
    e00_2 = sp.Matrix([1, 0, 0, 0])
    X2 = psi2 * psi2.T - e00_2 * e00_2.T
    D_mat = sp.diag(0, q)
    P0 = sp.diag(1, 0)
    P1 = sp.diag(0, 1)
    X1_a = _rat(1, 2) * (X2 + sp.kronecker_product(D_mat, P0) - sp.kronecker_product(P0, D_mat))
    X2_a = _rat(1, 2) * (X2 + sp.kronecker_product(P0, D_mat) - sp.kronecker_product(D_mat, P0))
    assert sp.simplify(partial_trace(X1_a, [2, 2], 0)) == sp.zeros(2, 2)
    assert sp.simplify(partial_trace(X2_a, [2, 2], 1)) == sp.zeros(2, 2)
    assert sp.simplify(X1_a + X2_a - X2) == sp.zeros(4, 4)
    # Exact eigenvalues of X1_a: +-sqrt(q)/2 on span{|00>,|11>}, +q/2 on |10>, -q/2 on |01>
    assert sp.simplify(X1_a[1, 1] + q * _rat(1, 2)) == 0
    assert sp.simplify(X1_a[2, 2] - q * _rat(1, 2)) == 0
    B_x1 = sp.Matrix([[X1_a[0, 0], X1_a[0, 3]], [X1_a[3, 0], X1_a[3, 3]]])
    assert sp.simplify(B_x1 * B_x1 - q * _rat(1, 4) * sp.eye(2)) == sp.zeros(2, 2)
    # Hence ||X1_a||_1 = 2*(sqrt(q)/2) + 2*(q/2) = q + sqrt(q) (and identical for X2_a)!

    # Dual for d = 2: H = (1/2)(P1 x P1 - P0 x P0) + (1/2) U_p
    H_a = sp.Matrix([
        [-_rat(1, 2) - _rat(1, 2) * sp.sqrt(q), 0, 0, _rat(1, 2) * sp.sqrt(1 - q)],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [_rat(1, 2) * sp.sqrt(1 - q), 0, 0, _rat(1, 2) + _rat(1, 2) * sp.sqrt(q)],
    ])
    H1_a = _rat(1, 2) * (P1 - P0)
    diff1_a = sp.simplify(H_a - sp.kronecker_product(sp.eye(2), H1_a))
    diff2_a = sp.simplify(H_a - sp.kronecker_product(H1_a, sp.eye(2)))
    assert sp.simplify(diff1_a * diff1_a - _rat(1, 4) * sp.eye(4)) == sp.zeros(4, 4)
    assert sp.simplify(diff2_a * diff2_a - _rat(1, 4) * sp.eye(4)) == sp.zeros(4, 4)
    dual_a = sp.simplify((H_a * X2).trace())
    assert sp.simplify(dual_a - (q + sp.sqrt(q))) == 0

    # 2. Exact 9x9 (d = 3) primal = dual check for Theorem 5.1(a) at asymmetric (1/4, 1/3, 5/12)
    p0_3a, p1_3a, p2_3a = _rat(1, 4), _rat(1, 3), _rat(5, 12)
    q_3a = sp.Integer(1) - p0_3a  # 3/4
    psi3_a = sp.Matrix([sp.sqrt(p0_3a), 0, 0, 0, sp.sqrt(p1_3a), 0, 0, 0, sp.sqrt(p2_3a)])
    e00_3 = sp.zeros(9, 1)
    e00_3[0] = sp.Integer(1)
    X3_a = psi3_a * psi3_a.T - e00_3 * e00_3.T
    P0_3 = sp.diag(1, 0, 0)
    Pperp_3 = sp.diag(0, 1, 1)
    D3_a = sp.diag(0, p1_3a, p2_3a)
    X1_3a = _rat(1, 2) * (X3_a + sp.kronecker_product(D3_a, P0_3) - sp.kronecker_product(P0_3, D3_a))
    X2_3a = _rat(1, 2) * (X3_a + sp.kronecker_product(P0_3, D3_a) - sp.kronecker_product(D3_a, P0_3))
    assert sp.simplify(partial_trace(X1_3a, [3, 3], 0)) == sp.zeros(3, 3)
    assert sp.simplify(partial_trace(X2_3a, [3, 3], 1)) == sp.zeros(3, 3)
    assert sp.simplify(X1_3a + X2_3a - X3_a) == sp.zeros(9, 9)
    primal_3a = sp.simplify(_rat(1, 2) * (exact_trace_norm(X1_3a) + exact_trace_norm(X2_3a)))
    assert sp.simplify(primal_3a - (q_3a + sp.sqrt(q_3a))) == 0

    phi_perp_3a = sp.Matrix([0, 0, 0, 0, sp.sqrt(p1_3a / q_3a), 0, 0, 0, sp.sqrt(p2_3a / q_3a)])
    Up_3a = (
        -sp.sqrt(q_3a) * (e00_3 * e00_3.T)
        + sp.sqrt(q_3a) * (phi_perp_3a * phi_perp_3a.T)
        + sp.sqrt(p0_3a) * (e00_3 * phi_perp_3a.T + phi_perp_3a * e00_3.T)
    )
    H_3a = _rat(1, 2) * (sp.kronecker_product(Pperp_3, Pperp_3) - sp.kronecker_product(P0_3, P0_3)) + _rat(1, 2) * Up_3a
    H1_3a = _rat(1, 2) * (Pperp_3 - P0_3)
    d1_3a = sp.simplify(H_3a - sp.kronecker_product(sp.eye(3), H1_3a))
    d2_3a = sp.simplify(H_3a - sp.kronecker_product(H1_3a, sp.eye(3)))
    for ev in list(d1_3a.eigenvals().keys()) + list(d2_3a.eigenvals().keys()):
        assert sp.simplify(_rat(1, 2) - sp.Abs(sp.simplify(ev))) >= 0
    dual_3a = sp.simplify((H_3a * X3_a).trace())
    assert sp.simplify(dual_3a - primal_3a) == 0

    # --- Part B: Theorem 5.1(b) all-d W1(|psi>, |01>) = 2 - (3/2)(p0+p1) + sqrt((p0+p1)^2/4 + p0*p1) ---
    # Exact symbolic 9x9 (d = 3) dual witness verification!
    p0_s, p1_s = sp.symbols("p0_s p1_s", positive=True)
    s_s = p0_s + p1_s
    p2_s = sp.Integer(1) - s_s
    r_s = sp.sqrt(s_s**2 * _rat(1, 4) + p0_s * p1_s)
    c_s = s_s / (sp.Integer(2) * r_s)
    x_s = sp.sqrt(p0_s * p1_s) / (sp.Integer(2) * r_s)

    H1_b = sp.diag(c_s, sp.Integer(0), sp.Integer(1))
    H2_b = sp.diag(sp.Integer(0), c_s, sp.Integer(1))
    H_b = sp.zeros(9, 9)
    H_b[0, 0] = c_s * _rat(1, 2)
    H_b[4, 4] = c_s * _rat(1, 2)
    H_b[0, 4] = x_s
    H_b[4, 0] = x_s
    H_b[1, 1] = -_rat(1, 2)
    H_b[2, 2] = _rat(1, 2)
    H_b[3, 3] = c_s
    H_b[5, 5] = (sp.Integer(1) + c_s) * _rat(1, 2)
    H_b[6, 6] = (sp.Integer(1) + c_s) * _rat(1, 2)
    H_b[7, 7] = _rat(1, 2)
    H_b[8, 8] = _rat(3, 2)

    D1_b = sp.simplify(H_b - sp.kronecker_product(sp.eye(3), H1_b))
    D2_b = sp.simplify(H_b - sp.kronecker_product(H2_b, sp.eye(3)))
    # Check 2x2 block on {0, 4} satisfies B^2 = (1/4) I_2!
    B1_04 = sp.Matrix([[D1_b[0, 0], D1_b[0, 4]], [D1_b[4, 0], D1_b[4, 4]]])
    B2_04 = sp.Matrix([[D2_b[0, 0], D2_b[0, 4]], [D2_b[4, 0], D2_b[4, 4]]])
    assert sp.simplify(B1_04 * B1_04 - _rat(1, 4) * sp.eye(2)) == sp.zeros(2, 2)
    assert sp.simplify(B2_04 * B2_04 - _rat(1, 4) * sp.eye(2)) == sp.zeros(2, 2)
    # Check diagonal entries outside {0, 4} lie in [-1/2, +1/2] (since 0 < c_s <= 1)
    assert sp.simplify(sp.Integer(4) * r_s**2 - s_s**2 - sp.Integer(4) * p0_s * p1_s) == 0
    allowed = (
        -_rat(1, 2),
        _rat(1, 2),
        sp.Integer(0),
        (sp.Integer(1) - c_s) * _rat(1, 2),
        (c_s - sp.Integer(1)) * _rat(1, 2),
    )
    for idx in (1, 2, 3, 5, 6, 7, 8):
        assert any(sp.simplify(D1_b[idx, idx] - cand) == 0 for cand in allowed), f"D1[{idx}]={D1_b[idx,idx]}"
        assert any(sp.simplify(D2_b[idx, idx] - cand) == 0 for cand in allowed), f"D2[{idx}]={D2_b[idx,idx]}"

    psi3 = sp.Matrix([sp.sqrt(p0_s), 0, 0, 0, sp.sqrt(p1_s), 0, 0, 0, sp.sqrt(p2_s)])
    e01_3 = sp.Matrix([0, 1, 0, 0, 0, 0, 0, 0, 0])
    dual_b = sp.simplify((psi3.T * H_b * psi3 - e01_3.T * H_b * e01_3)[0])
    target_b = sp.Integer(2) - _rat(3, 2) * s_s + r_s
    assert sp.simplify(dual_b - target_b) == 0

    # Exact degree-6 polynomial identity proving primal PSD excess A22 + B22 < q:
    poly_diff = sp.expand(
        (p0_s**2 + 6 * p0_s * p1_s + p1_s**2) * (p0_s**2 + 3 * p0_s * p1_s + p1_s**2) ** 2
        - (p0_s**3 + 6 * p0_s**2 * p1_s + 6 * p0_s * p1_s**2 + p1_s**3) ** 2
    )
    assert poly_diff == sp.Integer(4) * p0_s**3 * p1_s**3

    # Exact 9x9 (d = 3) primal matrix construction & verification for Theorem 5.1(b)
    # at BOTH maximally entangled (1/3, 1/3, 1/3) and asymmetric (1/4, 1/3, 5/12)!
    e00_9 = sp.zeros(9, 1); e00_9[0] = sp.Integer(1)
    e01_9 = sp.zeros(9, 1); e01_9[1] = sp.Integer(1)
    e02_9 = sp.zeros(9, 1); e02_9[2] = sp.Integer(1)
    e11_9 = sp.zeros(9, 1); e11_9[4] = sp.Integer(1)
    e21_9 = sp.zeros(9, 1); e21_9[7] = sp.Integer(1)
    e22_9 = sp.zeros(9, 1); e22_9[8] = sp.Integer(1)
    for pv0, pv1, pv2 in [(_rat(1, 3), _rat(1, 3), _rat(1, 3)), (_rat(1, 4), _rat(1, 3), _rat(5, 12))]:
        sv = pv0 + pv1
        rv = sp.sqrt(sv**2 * _rat(1, 4) + pv0 * pv1)
        cv = sv / (sp.Integer(2) * rv)
        spm = sp.sqrt((sp.Integer(1) - cv) * _rat(1, 2))
        spp = sp.sqrt((sp.Integer(1) + cv) * _rat(1, 2))
        v1p = spm * e00_9 + spp * e11_9
        v1m = spp * e00_9 - spm * e11_9
        v2p = spp * e00_9 + spm * e11_9
        v2m = -spm * e00_9 + spp * e11_9
        A11v = pv1 * (rv / sv + _rat(1, 2))
        m1v = pv1 * (rv / sv - _rat(1, 2))
        B11v = pv0 * (rv / sv + _rat(1, 2))
        m2v = pv0 * (rv / sv - _rat(1, 2))
        A12v = sp.sqrt(pv2) * (spp * sp.sqrt(pv1) - spm * sp.sqrt(pv0)) / cv
        B12v = sp.sqrt(pv2) * (spp * sp.sqrt(pv0) - spm * sp.sqrt(pv1)) / cv
        A22v = sp.simplify(A12v**2 / A11v)
        B22v = sp.simplify(B12v**2 / B11v)
        Delta2v = sp.simplify(pv2 - A22v - B22v)
        assert sp.simplify(Delta2v) > 0
        q1v = sp.simplify(A22v + Delta2v * _rat(1, 2))
        q2v = sp.simplify(B22v + Delta2v * _rat(1, 2))
        P1v = A11v * (v1p * v1p.T) + A12v * (v1p * e22_9.T + e22_9 * v1p.T) + q1v * (e22_9 * e22_9.T)
        P2v = B11v * (v2p * v2p.T) + B12v * (v2p * e22_9.T + e22_9 * v2p.T) + q2v * (e22_9 * e22_9.T)
        # Check P1v and P2v are strictly PSD (2x2 determinants > 0 and traces > 0)
        assert sp.simplify(A11v * q1v - A12v**2) > 0
        assert sp.simplify(B11v * q2v - B12v**2) > 0
        X1v = P1v - m1v * (v1m * v1m.T) - (pv1 + q2v) * (e01_9 * e01_9.T) + q2v * (e21_9 * e21_9.T) - q1v * (e02_9 * e02_9.T)
        X2v = P2v - m2v * (v2m * v2m.T) - (pv0 + q1v) * (e01_9 * e01_9.T) + q1v * (e02_9 * e02_9.T) - q2v * (e21_9 * e21_9.T)
        psiv = sp.sqrt(pv0) * e00_9 + sp.sqrt(pv1) * e11_9 + sp.sqrt(pv2) * e22_9
        Xv = psiv * psiv.T - e01_9 * e01_9.T
        assert sp.simplify(X1v + X2v - Xv) == sp.zeros(9, 9)
        assert sp.simplify(partial_trace(X1v, [3, 3], 0)) == sp.zeros(3, 3)
        assert sp.simplify(partial_trace(X2v, [3, 3], 1)) == sp.zeros(3, 3)
        # Positive and negative blocks of X1v (and X2v) are mutually orthogonal; check trace norm!
        nrm1v = sp.simplify((A11v + q1v) + q2v + m1v + (pv1 + q2v) + q1v)
        nrm2v = sp.simplify((B11v + q2v) + q1v + m2v + (pv0 + q1v) + q2v)
        primal_bv = sp.simplify((nrm1v + nrm2v) * _rat(1, 2))
        target_bv = sp.simplify(target_b.subs({p0_s: pv0, p1_s: pv1}))
        assert sp.simplify(primal_bv - target_bv) == 0

    # Concrete d = 3 maximally entangled |Phi_3+> vs |01> vs |00> Fidelity-W1 inversion check:
    phi3_01 = sp.simplify(target_b.subs({p0_s: _rat(1, 3), p1_s: _rat(1, 3)}))
    phi3_00 = _rat(2, 3) + sp.sqrt(_rat(2, 3))
    assert sp.simplify(phi3_01 - (sp.Integer(1) + sp.sqrt(2) * _rat(1, 3))) == 0
    assert sp.simplify(phi3_00 - phi3_01) > 0

    return {
        "thm5a_d2_d3_primal_dual_verified": True,
        "thm5b_d3_primal_dual_verified": True,
        "phi3_01": phi3_01,
        "phi3_00": phi3_00,
    }


def verify_theorem_6_1_werner_holevo() -> Dict[str, Dict[str, sp.Expr]]:
    """Verify Theorem 6.1(c) and Corollary 6.3 on exact d^2 x d^2 matrices for d = 2, 3, 4:
    both isotropic X_d (ratio d/2) and Heisenberg-clock Bell pair Y_d (ratio cot(pi/(2d))).
    """
    out: Dict[str, Dict[str, sp.Expr]] = {}
    expected_cot = {
        2: sp.Integer(1),
        3: sp.sqrt(3),
        4: sp.Integer(1) + sp.sqrt(2),
    }
    for d in (2, 3, 4):
        phi = sp.zeros(d * d, 1)
        for a in range(d):
            phi[a * d + a] = sp.sqrt(_rat(1, d))
        rho_phi = phi * phi.H
        X_iso = rho_phi - _rat(1, d * d) * sp.eye(d * d)
        assert partial_trace(X_iso, [d, d], 0) == sp.zeros(d, d)

        # Apply W_d otimes id_d on ker(tr_1): equals -1/(d-1) * X^{Gamma_1}
        WX_iso = -_rat(1, d - 1) * partial_transpose_first(X_iso, d)
        nrm_in = exact_trace_norm(X_iso)
        nrm_out = exact_trace_norm(WX_iso)
        ratio_iso = sp.simplify(nrm_out / nrm_in)
        assert sp.simplify(ratio_iso - _rat(d, 2 * (d - 1))) == 0

        # Heisenberg-clock Bell pair Y_d = |Phi_d+><Phi_d+| - (Z_d x I)|Phi_d+><Phi_d+|(Z_d* x I)
        omega = sp.expand_complex(sp.exp(sp.Integer(2) * sp.pi * sp.I * _rat(1, d)))
        psi_clk = sp.zeros(d * d, 1)
        for a in range(d):
            psi_clk[a * d + a] = sp.simplify(sp.expand_complex(omega**a)) * sp.sqrt(_rat(1, d))
        Y_clk = sp.simplify(rho_phi - psi_clk * psi_clk.H)
        assert sp.simplify(partial_trace(Y_clk, [d, d], 0)) == sp.zeros(d, d)
        assert sp.simplify(sp.expand_complex((phi.H * psi_clk)[0])) == 0

        # Trace norm of Y_clk is 2 (difference of two orthogonal pure states)
        # Compute ||Y_clk^{Gamma_1}||_1 directly from exact 2x2 off-diagonal blocks!
        Y_pt = partial_transpose_first(Y_clk, d)
        # Verify Y_pt is zero on diagonal |aa> and block-diagonal on pairs {|ab>, |ba>}
        pt_norm = sp.Integer(0)
        for a in range(d):
            assert sp.simplify(Y_pt[a * d + a, a * d + a]) == 0
            for b in range(a + 1, d):
                entry = sp.simplify(Y_pt[a * d + b, b * d + a])
                # Verify all other couplings in row a*d+b are zero
                for col in range(d * d):
                    if col != b * d + a:
                        assert sp.simplify(Y_pt[a * d + b, col]) == 0
                pt_norm += sp.Integer(2) * sp.simplify(sp.Abs(entry))
        pt_norm = sp.simplify(pt_norm)
        amp_clk = sp.simplify(pt_norm * _rat(1, 2))
        assert sp.simplify(amp_clk - expected_cot[d]) == 0
        ratio_clk = sp.simplify(amp_clk * _rat(1, d - 1))

        out[f"d={d}"] = {
            "eta_single": _rat(1, d - 1),
            "ratio_isotropic": ratio_iso,
            "amp_clock": amp_clk,
            "ratio_clock": ratio_clk,
        }
    return out


def audit_zero_float_ast(paths: Sequence[Path]) -> str:
    """Strict AST audit ensuring zero floats, zero numpy imports, and zero bare int/int divisions."""
    forbidden_modules = {"numpy", "scipy", "math"}
    float_type_name = "fl" + "oat"
    for path in paths:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and type(node.value).__name__ == float_type_name:
                raise AssertionError(f"Float literal {node.value!r} in {path}:{node.lineno}")
            if isinstance(node, ast.Name) and node.id == float_type_name:
                raise AssertionError(f"float() reference in {path}:{node.lineno}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name.split(".")[0] in forbidden_modules:
                        raise AssertionError(f"Forbidden import {alias.name} in {path}:{node.lineno}")
            if isinstance(node, ast.ImportFrom) and node.module:
                if node.module.split(".")[0] in forbidden_modules:
                    raise AssertionError(f"Forbidden import from {node.module} in {path}:{node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                if isinstance(node.left, ast.Constant) and isinstance(node.right, ast.Constant):
                    if isinstance(node.left.value, int) and isinstance(node.right.value, int):
                        raise AssertionError(f"Bare int/int division in {path}:{node.lineno}")
    return "ZERO_FLOAT_AST_CLEAN"


def main() -> None:
    this_file = Path(inspect.getfile(audit_zero_float_ast)).resolve()
    status = audit_zero_float_ast([this_file])
    r2 = verify_theorem_2_2_qec_codes()
    r3 = verify_theorem_3_1_krylov_stabilizer_and_w3()
    r4 = verify_theorem_4_1_ghz_coherence()
    r5 = verify_theorem_5_1_schmidt_geometry()
    r6 = verify_theorem_6_1_werner_holevo()
    print(f"AST Audit: {status}")
    print(f"Theorem 2.2 (QEC codes): {r2}")
    print(f"Theorem 3.1 (Krylov/Stabilizer/AME43/W3): {r3}")
    print(f"Theorem 4.1 (GHZ coherence surplus): {r4}")
    print(f"Theorem 5.1 (Schmidt-to-product & inversion): {r5}")
    print(f"Theorem 6.1 (Werner-Holevo amplification): {r6}")
    print("ALL ZERO-FLOAT SYMBOLIC VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
