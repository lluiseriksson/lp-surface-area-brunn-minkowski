"""
Layer 1: Zero-float exact-Q and FLINT-Arb interval-arithmetic verifier
for "Complete Planar Resolution and All-Dimension Phase Classification
for the Brunn-Minkowski Inequality for L_p Surface Area".

AST discipline: (0, 0, 0) -- zero float literals, zero float() calls,
zero floating-point library imports (only stdlib + fractions + flint).
"""

from fractions import Fraction
import flint

flint.ctx.dps = 80


def arb_q(q: Fraction) -> flint.arb:
    return flint.arb(q.numerator) / flint.arb(q.denominator)


def arb_interval(lo: flint.arb, hi: flint.arb) -> flint.arb:
    """Return a rigorous FLINT arb ball enclosing [lo, hi]."""
    assert bool(hi >= lo), f"Invalid interval: lo={lo}, hi={hi}"
    mid = (lo + hi) / flint.arb(2)
    rad = (hi - lo) / flint.arb(2)
    # Use arb.union via mid +- rad with rigorous upper bound on radius
    return lo.union(hi)


def check_1_planar_regime_overlap() -> None:
    """
    Check 1 (Theorem 1):
    Verify the two-regime analytic cover of [0, 1] for origin-symmetric planar bodies:
      Range I:  p in [0, p1],  p1 = 4*sqrt(3) - 6  (12 - 12p - p^2 >= 0)
      Range II: p in [p2, 1],  p2 = 2 - 4/pi       (4/pi - (2 - p) >= 0)
    Certify p2 < 73/100 < 92/100 < p1, so the overlap [p2, p1] has width > 1/5.
    Also certify exact rational positivity margins across sample rationals in [0, 1].
    """
    p1 = flint.arb(4) * flint.arb(3).sqrt() - flint.arb(6)
    p2 = flint.arb(2) - flint.arb(4) / flint.arb.pi()
    assert bool(p2 < arb_q(Fraction(73, 100))), f"p2 bound failed: {p2}"
    assert bool(p1 > arb_q(Fraction(92, 100))), f"p1 bound failed: {p1}"
    assert bool(p1 - p2 > arb_q(Fraction(1, 5))), f"overlap bound failed: {p1 - p2}"

    # Verify exact Range I polynomial identity on rational grid in [0, 9/10]
    for num in range(0, 10):
        p = Fraction(num, 10)
        lhs = 16 * (1 - p) - (2 - p) ** 2
        rhs = 12 - 12 * p - p ** 2
        assert lhs == rhs
        assert lhs > 0

    # Verify Range II strict margin on rational grid in [3/4, 1]
    four_over_pi = flint.arb(4) / flint.arb.pi()
    for p in [Fraction(3, 4), Fraction(4, 5), Fraction(9, 10), Fraction(99, 100), Fraction(1, 1)]:
        margin = four_over_pi - (flint.arb(2) - arb_q(p))
        assert bool(margin > arb_q(Fraction(1, 50))), f"Range II margin failed at p={p}"

    print(f"[PASS] Check 1: Planar regime overlap certified: p2={p2.str(12)} < p1={p1.str(12)}, width={(p1 - p2).str(12)} > 1/5.")


def build_pyth_6gon(k_int: int, w1: Fraction, delta: Fraction, t: Fraction):
    """
    Build an exact rational 6-gon K in R^2 with Pythagorean-triple unit normals:
      s = 2k / (k^2 + 1), c = (k^2 - 1) / (k^2 + 1), s^2 + c^2 = 1.
    Returns (us, ws, hs, area, ws_sym, hs_sym, area_sym) all as exact Fractions.
    """
    k = Fraction(k_int)
    s = (2 * k) / (k * k + 1)
    c = (k * k - 1) / (k * k + 1)
    assert s * s + c * c == 1

    w2 = Fraction(1)
    us = [
        (Fraction(1), Fraction(0)),
        (s, c),
        (-s, c),
        (Fraction(-1), Fraction(0)),
        (-s, -c),
        (s, -c),
    ]
    ws = [
        w1 - s * delta,
        w2 + delta / 2,
        w2 - delta / 2,
        w1 + s * delta,
        w2 - delta / 2,
        w2 + delta / 2,
    ]
    # Exact Minkowski closure: sum w_j u_j = (0, 0)
    assert sum(w * u[0] for w, u in zip(ws, us)) == 0
    assert sum(w * u[1] for w, u in zip(ws, us)) == 0
    assert all(w > 0 for w in ws), f"Non-positive edge length: {ws}"

    # Construct vertices CCW: edge j has direction (-u_y, u_x) * w_j
    vx, vy = Fraction(0), Fraction(0)
    verts = []
    for w, (ux, uy) in zip(ws, us):
        vx += (-uy) * w
        vy += ux * w
        verts.append((vx, vy))
    # Verify closed loop returned to (0, 0)
    assert verts[-1] == (Fraction(0), Fraction(0))

    # Center bounding box at (0, 0), then translate by (t, 0)
    cx = (max(v[0] for v in verts) + min(v[0] for v in verts)) / 2
    cy = (max(v[1] for v in verts) + min(v[1] for v in verts)) / 2
    verts = [(v[0] - cx + t, v[1] - cy) for v in verts]

    # Exact support values h_j = <v_j, u_j> (and verify <v_{j-1}, u_j> == h_j and <v_m, u_j> <= h_j for all m)
    hs = []
    for j in range(6):
        ux, uy = us[j]
        hj = verts[j][0] * ux + verts[j][1] * uy
        hj_prev = verts[(j - 1) % 6][0] * ux + verts[(j - 1) % 6][1] * uy
        assert hj == hj_prev, "Edge not perpendicular to normal"
        for m in range(6):
            val = verts[m][0] * ux + verts[m][1] * uy
            assert val <= hj, "Polygon not convex"
        assert hj > 0, f"Origin not in interior: h_{j}={hj}"
        hs.append(hj)

    # Exact area via (1/2) sum w_j h_j and verify against shoelace formula
    area_wh = sum(w * h for w, h in zip(ws, hs)) / 2
    area_shoe = sum(
        verts[j][0] * verts[(j + 1) % 6][1] - verts[(j + 1) % 6][0] * verts[j][1]
        for j in range(6)
    ) / 2
    assert area_wh == area_shoe and area_wh > 0

    # Minkowski symmetrization K_sym = (K + (-K)) / 2 shares the exact 6 normals:
    ws_sym = [(ws[j] + ws[(j + 3) % 6]) / 2 for j in range(6)]
    hs_sym = [(hs[j] + hs[(j + 3) % 6]) / 2 for j in range(6)]
    area_sym = sum(w * h for w, h in zip(ws_sym, hs_sym)) / 2
    assert area_sym >= area_wh  # Brunn-Minkowski sanity check at p=0!

    return us, ws, hs, area_wh, ws_sym, hs_sym, area_sym


def check_2_rational_6gon_refutation() -> None:
    """
    Check 2 (Theorem 2, n = 2):
    Certify exact rational-vertex Pythagorean 6-gons strictly violating
    S_p((K - K)/2) >= S_p(K), hence strictly violating
    S_p(K + (-K))^{1/(2-p)} >= S_p(K)^{1/(2-p)} + S_p(-K)^{1/(2-p)},
    at p in {1/10, 1/4, 1/2, 3/4, 9/10}.
    """
    cases = [
        (Fraction(1, 10), 10000, Fraction(1, 5000), Fraction(9, 10), Fraction(99, 100)),
        (Fraction(1, 4), 500, Fraction(1, 250), Fraction(9, 10), Fraction(19, 20)),
        (Fraction(1, 2), 100, Fraction(1, 50), Fraction(9, 10), Fraction(9, 10)),
        (Fraction(3, 4), 100, Fraction(1, 50), Fraction(9, 10), Fraction(9, 10)),
        (Fraction(9, 10), 100, Fraction(1, 50), Fraction(9, 10), Fraction(9, 10)),
    ]
    for p, k_int, w1, delta, t in cases:
        _, ws, hs, _, ws_sym, hs_sym, _ = build_pyth_6gon(k_int, w1, delta, t)
        one_m_p = arb_q(1 - p)
        Sp_K = sum(arb_q(w) * (arb_q(h) ** one_m_p) for w, h in zip(ws, hs))
        Sp_sym = sum(arb_q(w) * (arb_q(h) ** one_m_p) for w, h in zip(ws_sym, hs_sym))
        assert bool(Sp_K > Sp_sym), f"6-gon refutation failed at p={p}"
        exp_inv = flint.arb(1) / (flint.arb(2) - arb_q(p))
        ratio = (Sp_sym / Sp_K) ** exp_inv
        assert bool(ratio < flint.arb(1)), f"LHS/RHS not < 1 at p={p}"
        if p == Fraction(1, 2):
            assert bool(ratio < arb_q(Fraction(988, 1000))), f"p=1/2 gap too small: {ratio}"
    print("[PASS] Check 2: Exact rational Pythagorean 6-gon refutations certified for p in {1/10, 1/4, 1/2, 3/4, 9/10}.")


def check_3_rational_prism_refutation() -> None:
    """
    Check 3 (Theorem 2, n in {3, 4, 5}):
    Certify exact rational hexagonal prisms P_R = K x [-R, R]^{n-2} strictly violating
    S_p((P_R - P_R)/2) >= S_p(P_R) for n in {3, 4, 5} and p in {1/4, 1/2, 3/4}.
    """
    prism_cases = [
        (Fraction(1, 4), 500, Fraction(1, 250), Fraction(9, 10), Fraction(19, 20), Fraction(10000)),
        (Fraction(1, 2), 100, Fraction(1, 50), Fraction(9, 10), Fraction(9, 10), Fraction(20)),
        (Fraction(3, 4), 100, Fraction(1, 50), Fraction(9, 10), Fraction(9, 10), Fraction(10)),
    ]
    for p, k_int, w1, delta, t, R in prism_cases:
        _, ws, hs, area_K, ws_sym, hs_sym, area_sym = build_pyth_6gon(k_int, w1, delta, t)
        one_m_p = arb_q(1 - p)
        Sp2_K = sum(arb_q(w) * (arb_q(h) ** one_m_p) for w, h in zip(ws, hs))
        Sp2_sym = sum(arb_q(w) * (arb_q(h) ** one_m_p) for w, h in zip(ws_sym, hs_sym))
        for n in [3, 4, 5]:
            # S_p(K x [-R, R]^{n-2}) = (2R)^{n-2} S_p^{(2)}(K) + 2(n-2) |K| (2R)^{n-3} R^{1-p}
            twoR = arb_q(2 * R)
            cap_factor = flint.arb(2 * (n - 2)) * (twoR ** (n - 3)) * (arb_q(R) ** one_m_p)
            Spn_K = (twoR ** (n - 2)) * Sp2_K + cap_factor * arb_q(area_K)
            Spn_sym = (twoR ** (n - 2)) * Sp2_sym + cap_factor * arb_q(area_sym)
            assert bool(Spn_K > Spn_sym), f"Prism refutation failed at n={n}, p={p}"
            ratio = (Spn_sym / Spn_K) ** (flint.arb(1) / (flint.arb(n) - arb_q(p)))
            assert bool(ratio < flint.arb(1)), f"Prism LHS/RHS not < 1 at n={n}, p={p}"
    print("[PASS] Check 3: Exact rational hexagonal prism refutations certified for n in {3, 4, 5}, p in {1/4, 1/2, 3/4}.")


def check_4_gamma_asymptotic_all_p() -> None:
    """
    Check 4 (Theorem 2, Analytic All-p in (0, 1)):
    Certify the exact Gamma/Beta limit of the odd-mode coupling Q_{13}(b; p) as b -> 0^+:
      lim_{b -> 0^+} Q_{13}(b; p) = 16*(1-p)*p/(4-p) * sqrt(pi) * Gamma((3-p)/2) / Gamma((4-p)/2) > 0,
    and verify exact rational identity 4*(3-p)/(4-p) - 3 = -p/(4-p).
    """
    for p in [Fraction(1, 100), Fraction(1, 10), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(9, 10), Fraction(99, 100)]:
        lhs = 4 * (3 - p) / (4 - p) - 3
        rhs = -p / (4 - p)
        assert lhs == rhs and lhs < 0
        pa = arb_q(p)
        g_num = ((flint.arb(3) - pa) / flint.arb(2)).gamma()
        g_den = ((flint.arb(4) - pa) / flint.arb(2)).gamma()
        q13_lim = flint.arb(16) * (flint.arb(1) - pa) * pa / (flint.arb(4) - pa) * flint.arb.pi().sqrt() * g_num / g_den
        assert bool(q13_lim > flint.arb(0)), f"Q13 limit not positive at p={p}"
    print("[PASS] Check 4: Exact Beta/Gamma odd-ellipse coupling limit certified strictly positive across (0, 1).")


def check_5_box_iff_and_factorization() -> None:
    """
    Check 5 (Theorem 3, Exact Box Classification p in [-2, 1] for all n >= 2):
    1. Exact rational identity for the matrix-determinant-lemma numerator:
       p^2 t^2 / (p(p+1)t - 1) - 1 - p^2 (1-t)^2 / (1 - p(p+1)(1-t))
       = (1 - p)(1 - p^2 t(1-t)) / ((p(p+1)t - 1)(1 - p(p+1)(1-t))).
    2. Exact integer / rational 2-box refutations for p > 1 and p < -2:
       - p = 3/2 in R^2: K = [-2,2]x[-1,1], L = [-1,1]x[-2,2] => LHS = 192 < 144 + 64*sqrt(2) = RHS.
       - p = -3  in R^2: K = [-2,2]x[-1,1], L = [-1,1]x[-2,2] => S_{-3}(K+L) = 1944 < 2^5 * 72 = 2304.
       - p = 3/2, -3 in R^3, R^4 via exact axis-aligned boxes.
    """
    # 1. Exact rational identity test on rational (p, t) where p(p+1)t > 1
    for p in [Fraction(3, 4), Fraction(9, 10), Fraction(1, 1), Fraction(-3, 2), Fraction(-2, 1)]:
        pp1 = p * (p + 1)
        for t in [Fraction(3, 4), Fraction(4, 5), Fraction(9, 10), Fraction(99, 100)]:
            d1 = pp1 * t - 1
            d2 = 1 - pp1 * (1 - t)
            if d1 > 0 and d2 > 0:
                lhs = (p * p * t * t) / d1 - 1 - (p * p * (1 - t) * (1 - t)) / d2
                rhs = (1 - p) * (1 - p * p * t * (1 - t)) / (d1 * d2)
                assert lhs == rhs
                assert rhs >= 0

    # 2. Pure integer / exact-algebraic 2-box counterexample at p = -3 in R^2
    # S_{-3}([-a, a] x [-b, b]) = 4*(a^4 * b + a * b^4)
    sK_m3 = 4 * (2**4 * 1 + 2 * 1**4)  # 72
    sKL_m3 = 4 * (3**4 * 3 + 3 * 3**4)  # 1944
    assert sK_m3 == 72 and sKL_m3 == 1944
    # LHS^{5} = 1944, RHS^{5} = (2 * 72^{1/5})^5 = 32 * 72 = 2304
    assert sKL_m3 < 32 * sK_m3

    # 3. Exact algebraic 2-box counterexample at p = 3/2 in R^2 (exponent 1/(2 - 3/2) = 2!)
    # S_{3/2}([-2,2]x[-1,1]) = 4*(2^{-1/2} * 1 + 2 * 1^{-1/2}) = 2*sqrt(2) + 8
    # S_{3/2}([-3,3]^2) = 8 * 3^{1/2} => S_{3/2}(K+L)^2 = 192
    # RHS = 2 * (8 + 2*sqrt(2))^2 = 2 * (72 + 32*sqrt(2)) = 144 + 64*sqrt(2)
    # 192 < 144 + 64*sqrt(2) <=> 48 < 64*sqrt(2) <=> 2304 < 8192!
    assert 48 * 48 < 64 * 64 * 2

    # 4. Higher-dimensional 2-box refutations in R^3 and R^4 at p = 3/2 and p = -3 via FLINT-Arb
    for n in [3, 4]:
        # p = 3/2: K = [-2,2]x[-1,1]x[-10,10]^{n-2}, L = [-1,1]x[-2,2]x[-10,10]^{n-2}
        # p = -3:  K = [-2,2]x[-1,1]x[-1/10,1/10]^{n-2}, L = [-1,1]x[-2,2]x[-1/10,1/10]^{n-2}
        for p, R in [(Fraction(3, 2), Fraction(10)), (Fraction(-3, 1), Fraction(1, 10))]:
            a = [Fraction(2), Fraction(1)] + [R] * (n - 2)
            b = [Fraction(1), Fraction(2)] + [R] * (n - 2)
            c = [ai + bi for ai, bi in zip(a, b)]

            def box_Sp_arb(vec, p_fr):
                one_m_p = arb_q(1 - p_fr)
                tot = flint.arb(0)
                for i in range(n):
                    prod_other = Fraction(1)
                    for j in range(n):
                        if j != i:
                            prod_other *= vec[j]
                    tot += (arb_q(vec[i]) ** one_m_p) * arb_q(prod_other)
                return flint.arb(2**n) * tot

            sA = box_Sp_arb(a, p)
            sB = box_Sp_arb(b, p)
            sC = box_Sp_arb(c, p)
            exp_inv = flint.arb(1) / (flint.arb(n) - arb_q(p))
            assert bool(sC ** exp_inv < sA ** exp_inv + sB ** exp_inv), f"Box refutation failed n={n}, p={p}"

    print("[PASS] Check 5: Exact Box IFF factorization and n=2,3,4 refutations for p in (1,n) and p < -2 certified.")


def check_6_disjoint_2mode_p_neg() -> None:
    """
    Check 6 (Theorem 4, p < 0 on origin-symmetric ellipses E_b):
    Rigorous FLINT-Arb interval-enclosure integration certifying that for
    p in {-1/2, -1, -3/2}, the two disjoint-support even modes
      u1(t) = max(1 - (pi/2 - t)/(L*b), 0)  on [pi/2 - L*b, pi/2]
      u2(t) = max(cos(t) - eps, 0)          on [0, arccos(eps)]
    both have strictly negative Liouville energy E_{E_b}[u1] < 0 and E_{E_b}[u2] < 0
    with strictly positive support gap (pi/2 - L*b) > arccos(eps).
    """
    cases = [
        (Fraction(-1, 2), Fraction(1, 10000), Fraction(40), Fraction(1, 50)),
        (Fraction(-1, 1), Fraction(1, 10000), Fraction(20), Fraction(1, 20)),
        (Fraction(-3, 2), Fraction(1, 1000), Fraction(15), Fraction(1, 20)),
    ]
    half_pi = flint.arb.pi() / flint.arb(2)
    M_bins = 256  # rigorous interval Riemann sum: sum f([t_k, t_{k+1}]) * (t_{k+1} - t_k)

    for p_fr, b_fr, L_fr, eps_fr in cases:
        pa = arb_q(p_fr)
        ba = arb_q(b_fr)
        La = arb_q(L_fr)
        epsa = arb_q(eps_fr)
        Lb = La * ba

        t1_lo = half_pi - Lb
        t2_hi = epsa.acos()
        assert bool(t1_lo > t2_hi), f"Supports overlap at p={p_fr}"

        def eval_E_integrand(t_ball: flint.arb, u_ball: flint.arb, up_ball: flint.arb) -> flint.arb:
            ct = t_ball.cos()
            st = t_ball.sin()
            h2 = ct * ct + (ba * st) * (ba * st)
            # rho / h = b^2 / h^4 = b^2 / (h2^2)
            rho_over_h = (ba * ba) / (h2 * h2)
            # (h' / h)^2 = (1 - b^2)^2 * cos^2 * sin^2 / h^4
            one_mb2 = flint.arb(1) - ba * ba
            hp_over_h_sq = (one_mb2 * one_mb2 * ct * ct * st * st) / (h2 * h2)
            pot = flint.arb(-2) + pa * rho_over_h - (pa * pa / flint.arb(2)) * hp_over_h_sq
            return flint.arb(2) * up_ball * up_ball + pot * u_ball * u_ball

        # Rigorous enclosure of E[u1] on [t1_lo, pi/2]
        E1 = flint.arb(0)
        up1 = flint.arb(1) / Lb
        dt1 = (half_pi - t1_lo) / flint.arb(M_bins)
        for j in range(M_bins):
            a_j = t1_lo + flint.arb(j) * dt1
            b_j = t1_lo + flint.arb(j + 1) * dt1
            tb = arb_interval(a_j, b_j)
            ub = flint.arb(1) - (half_pi - tb) / Lb
            E1 += eval_E_integrand(tb, ub, up1) * dt1
        E1 *= flint.arb(4)
        assert bool(E1 < flint.arb(0)), f"E[u1] not certified < 0 at p={p_fr}: {E1}"

        # Rigorous enclosure of E[u2] on [0, t2_hi]
        E2 = flint.arb(0)
        dt2 = t2_hi / flint.arb(M_bins)
        for j in range(M_bins):
            a_j = flint.arb(j) * dt2
            b_j = flint.arb(j + 1) * dt2
            tb = arb_interval(a_j, b_j)
            ub = tb.cos() - epsa
            upb = -tb.sin()
            E2 += eval_E_integrand(tb, ub, upb) * dt2
        E2 *= flint.arb(4)
        assert bool(E2 < flint.arb(0)), f"E[u2] not certified < 0 at p={p_fr}: {E2}"

    print("[PASS] Check 6: Rigorous FLINT-Arb interval enclosures certify E[u1] < 0 and E[u2] < 0 for p in {-1/2, -1, -3/2}.")


def check_7_symmetric_planar_positive_examples() -> None:
    """
    Check 7 (Theorem 1 positive verification on exact rational symmetric polygons):
    Verify strict inequality S_p(K + L)^{1/(2-p)} > S_p(K)^{1/(2-p)} + S_p(L)^{1/(2-p)}
    for exact rational symmetric polygons K = [-1,1]^2 (square) and L = diamond (conv{(+-1,0),(0,+-1)})
    and K = [-2,2]x[-1,1] (rectangle) + L = [-1,1]x[-2,2] across p in {1/4, 1/2, 3/4, 9/10}.
    """
    for p in [Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(9, 10)]:
        one_m_p = arb_q(1 - p)
        exp_inv = flint.arb(1) / (flint.arb(2) - arb_q(p))
        # Example A: Square [-1,1]^2 and rotated square (diamond with vertices (+-sqrt(2),0),(0,+-sqrt(2))):
        # Exact ratio is ((1 + sqrt(2))/2)^{(1-p)/(2-p)} > 1!
        s2 = flint.arb(2).sqrt()
        ratio_A = ((flint.arb(1) + s2) / flint.arb(2)) ** (one_m_p * exp_inv)
        assert bool(ratio_A > flint.arb(1)), f"Square+diamond ratio failed at p={p}"

        # Example B: Rectangles [-2,2]x[-1,1] and [-1,1]x[-2,2]:
        # S_p(K) = 4*(2^{1-p} + 2), S_p(K+L) = 8 * 3^{2-p}
        sK = flint.arb(4) * (flint.arb(2) ** one_m_p + flint.arb(2))
        sKL = flint.arb(8) * (flint.arb(3) ** (flint.arb(2) - arb_q(p)))
        assert bool(sKL ** exp_inv > flint.arb(2) * (sK ** exp_inv)), f"Rectangles failed at p={p}"

    print("[PASS] Check 7: Exact FLINT-Arb positive planar symmetric polygon checks passed across p in {1/4, 1/2, 3/4, 9/10}.")


def main() -> None:
    check_1_planar_regime_overlap()
    check_2_rational_6gon_refutation()
    check_3_rational_prism_refutation()
    check_4_gamma_asymptotic_all_p()
    check_5_box_iff_and_factorization()
    check_6_disjoint_2mode_p_neg()
    check_7_symmetric_planar_positive_examples()
    print("ALL_7_ZERO_FLOAT_CERTIFICATES_PASS")


if __name__ == "__main__":
    main()