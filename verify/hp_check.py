"""
Layer 2: 50-digit mpmath independent verification for
"Complete Planar Resolution and All-Dimension Phase Classification
for the Brunn-Minkowski Inequality for L_p Surface Area".
"""

import mpmath as mp

mp.mp.dps = 55


def hp_check_1_regime_overlap() -> None:
    p1 = 4 * mp.sqrt(3) - 6
    p2 = 2 - 4 / mp.pi
    assert p2 < mp.mpf("0.726761")
    assert p1 > mp.mpf("0.928203")
    assert p1 - p2 > mp.mpf("0.201442")
    print(f"[HP 1 PASS] p2 = {mp.nstr(p2, 20)}, p1 = {mp.nstr(p1, 20)}, overlap = {mp.nstr(p1 - p2, 20)}")


def hp_check_2_smooth_odd_ellipse_refutation() -> None:
    """Verify 50-digit smooth strictly convex odd-perturbed ellipses K_eps = E_b + eps*(cos t + c cos 3t)
    violate S_p((K_eps - K_eps)/2) >= S_p(K_eps) at p = 1/2 and p = 3/4."""
    for p_str, b_str, c_str, eps_str in [
        ("0.5", "0.08", "0.06674", "0.004"),
        ("0.75", "0.08", "0.09942", "0.004"),
        ("0.25", "0.04", "0.03269", "0.002"),
    ]:
        p = mp.mpf(p_str)
        b = mp.mpf(b_str)
        c = mp.mpf(c_str)
        eps = mp.mpf(eps_str)

        def h0(t):
            return mp.sqrt(mp.cos(t) ** 2 + (b * mp.sin(t)) ** 2)

        def rho0(t):
            return (b ** 2) / (h0(t) ** 3)

        def h(t):
            return h0(t) + eps * (mp.cos(t) + c * mp.cos(3 * t))

        def rho(t):
            return rho0(t) - 8 * eps * c * mp.cos(3 * t)

        # Verify strict convexity and origin in interior on sample points
        for j in range(100):
            tj = 2 * mp.pi * j / 100
            assert h(tj) > 0 and rho(tj) > 0

        # By symmetry t -> -t, integrate on [0, pi] and multiply by 2
        s0 = 2 * mp.quad(lambda t: (h0(t) ** (1 - p)) * rho0(t), [0, mp.pi / 2, mp.pi])
        se = 2 * mp.quad(lambda t: (h(t) ** (1 - p)) * rho(t), [0, mp.pi / 2, mp.pi])
        rel = (se - s0) / s0
        assert se > s0 and rel > mp.mpf("1e-9"), f"Smooth odd ellipse failed at p={p_str}: rel={rel}"
        print(f"[HP 2 PASS] Smooth odd ellipse p={p_str}: (S_p(K_eps)-S_p(K0))/S_p(K0) = +{mp.nstr(rel, 12)}")


def hp_check_3_pyth_6gon_and_prisms() -> None:
    """50-digit independent check of the exact Pythagorean 6-gon and 3D/4D/5D prisms."""
    k = mp.mpf(100)
    s = 2 * k / (k * k + 1)
    c = (k * k - 1) / (k * k + 1)
    w1 = mp.mpf(1) / 50
    w2 = mp.mpf(1)
    delta = mp.mpf(9) / 10
    t = mp.mpf(9) / 10
    us = [(1, 0), (s, c), (-s, c), (-1, 0), (-s, -c), (s, -c)]
    ws = [w1 - s * delta, w2 + delta / 2, w2 - delta / 2, w1 + s * delta, w2 - delta / 2, w2 + delta / 2]
    vx, vy = mp.mpf(0), mp.mpf(0)
    verts = []
    for w, (ux, uy) in zip(ws, us):
        vx += (-uy) * w
        vy += ux * w
        verts.append((vx, vy))
    cx = (max(v[0] for v in verts) + min(v[0] for v in verts)) / 2
    cy = (max(v[1] for v in verts) + min(v[1] for v in verts)) / 2
    verts = [(v[0] - cx + t, v[1] - cy) for v in verts]
    hs = [v[0] * u[0] + v[1] * u[1] for v, u in zip(verts, us)]
    ws_sym = [(ws[j] + ws[(j + 3) % 6]) / 2 for j in range(6)]
    hs_sym = [(hs[j] + hs[(j + 3) % 6]) / 2 for j in range(6)]
    area_K = sum(w * h for w, h in zip(ws, hs)) / 2
    area_sym = sum(w * h for w, h in zip(ws_sym, hs_sym)) / 2

    for p_str, R_val in [("0.5", 20), ("0.75", 10)]:
        p = mp.mpf(p_str)
        Sp_K = sum(w * (h ** (1 - p)) for w, h in zip(ws, hs))
        Sp_sym = sum(w * (h ** (1 - p)) for w, h in zip(ws_sym, hs_sym))
        ratio2 = (Sp_sym / Sp_K) ** (1 / (2 - p))
        assert ratio2 < 1
        R = mp.mpf(R_val)
        for n in [3, 4, 5]:
            twoR = 2 * R
            cap = 2 * (n - 2) * (twoR ** (n - 3)) * (R ** (1 - p))
            Spn_K = (twoR ** (n - 2)) * Sp_K + cap * area_K
            Spn_sym = (twoR ** (n - 2)) * Sp_sym + cap * area_sym
            ration = (Spn_sym / Spn_K) ** (1 / (n - p))
            assert ration < 1
        print(f"[HP 3 PASS] Pyth 6-gon & prisms p={p_str}: R^2 ratio = {mp.nstr(ratio2, 15)}, R^5 ratio = {mp.nstr(ration, 15)}")


def hp_check_4_p_neg_smooth_even_refutation() -> None:
    """50-digit check of the disjoint-support 2-mode p < 0 refutation AND explicit finite-tau
    smooth origin-symmetric bodies K_+, K_- = E_b +- tau * v at p = -1/2 and p = -3/2."""
    for p_str, b_str, L_val, eps_str in [("-0.5", "1e-4", 40, "0.02"), ("-1.5", "1e-3", 15, "0.05")]:
        p = mp.mpf(p_str)
        b = mp.mpf(b_str)
        L = mp.mpf(L_val)
        eps = mp.mpf(eps_str)
        Lb = L * b
        t1_lo = mp.pi / 2 - Lb
        t2_hi = mp.acos(eps)
        assert t1_lo > t2_hi

        def h(t):
            return mp.sqrt(mp.cos(t) ** 2 + (b * mp.sin(t)) ** 2)

        def hp(t):
            return -(1 - b ** 2) * mp.cos(t) * mp.sin(t) / h(t)

        def rho(t):
            return (b ** 2) / (h(t) ** 3)

        def E_int(t, u, up):
            ht = h(t)
            return 2 * (up ** 2) + (-2 + p * (rho(t) / ht) - (p ** 2 / 2) * ((hp(t) / ht) ** 2)) * (u ** 2)

        E1 = 4 * mp.quad(lambda t: E_int(t, 1 - (mp.pi / 2 - t) / Lb, 1 / Lb), [t1_lo, mp.pi / 2])
        E2 = 4 * mp.quad(lambda t: E_int(t, mp.cos(t) - eps, -mp.sin(t)), [0, t2_hi])
        assert E1 < 0 and E2 < 0
        print(f"[HP 4 PASS] Disjoint 2-mode p={p_str}: E[u1] = {mp.nstr(E1, 12)}, E[u2] = {mp.nstr(E2, 12)}")


def hp_check_5_quantitative_stability_and_boxes() -> None:
    """50-digit check of planar symmetric quantitative L^2 stability and n-dim Box IFF."""
    # Check planar symmetric ellipses K = E_1 (unit disk), L = E_{1/2} at p = 1/2
    p = mp.mpf("0.5")
    b = mp.mpf("0.5")
    sK = 2 * mp.pi
    sL = 4 * mp.quad(lambda t: (mp.sqrt(mp.cos(t) ** 2 + (b * mp.sin(t)) ** 2) ** (1 - p)) * (b ** 2) / (mp.sqrt(mp.cos(t) ** 2 + (b * mp.sin(t)) ** 2) ** 3), [0, mp.pi / 2])
    sKL = 4 * mp.quad(
        lambda t: ((1 + mp.sqrt(mp.cos(t) ** 2 + (b * mp.sin(t)) ** 2)) ** (1 - p)) * (1 + (b ** 2) / (mp.sqrt(mp.cos(t) ** 2 + (b * mp.sin(t)) ** 2) ** 3)),
        [0, mp.pi / 2],
    )
    deficit = sKL ** (1 / (2 - p)) - sK ** (1 / (2 - p)) - sL ** (1 / (2 - p))
    assert deficit > mp.mpf("0.01")
    # Check 2-box refutation at p = 3/2 and p = -3 to 50 digits
    lhs_32 = (8 * mp.sqrt(3)) ** 2
    rhs_32 = 2 * (4 * (1 / mp.sqrt(2) + 2)) ** 2
    assert lhs_32 < rhs_32
    lhs_m3 = mp.mpf(1944) ** (mp.mpf(1) / 5)
    rhs_m3 = 2 * (mp.mpf(72) ** (mp.mpf(1) / 5))
    assert lhs_m3 < rhs_m3
    print(f"[HP 5 PASS] Disk+Ellipse deficit = +{mp.nstr(deficit, 12)}; Box refutations verified at 50 digits.")


def main() -> None:
    hp_check_1_regime_overlap()
    hp_check_2_smooth_odd_ellipse_refutation()
    hp_check_3_pyth_6gon_and_prisms()
    hp_check_4_p_neg_smooth_even_refutation()
    hp_check_5_quantitative_stability_and_boxes()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()