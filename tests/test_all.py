"""
Layer 3: Comprehensive pytest (-W error) suite with adversarial negative controls
for L_p Surface Area Brunn-Minkowski resolution and phase classification.
"""

import ast
from fractions import Fraction
from pathlib import Path
import sys

import flint
import numpy as np
import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_discipline() -> None:
    """Enforce strict AST (0, 0, 0) discipline on verify/verify_zero_float.py."""
    src = (REPO_ROOT / "verify" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_lits = sum(
        1 for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)
    )
    float_calls = sum(
        1
        for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
    )
    banned = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "random"}
    bad_imports = 0
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            bad_imports += sum(1 for a in n.names if a.name.split(".")[0] in banned)
        elif isinstance(n, ast.ImportFrom) and n.module:
            if n.module.split(".")[0] in banned:
                bad_imports += 1
    assert (float_lits, float_calls, bad_imports) == (0, 0, 0)


def test_layer1_all_seven_certificates() -> None:
    """Run all 7 zero-float / FLINT-Arb certificates end-to-end."""
    vzf.check_1_planar_regime_overlap()
    vzf.check_2_rational_6gon_refutation()
    vzf.check_3_rational_prism_refutation()
    vzf.check_4_gamma_asymptotic_all_p()
    vzf.check_5_box_iff_and_factorization()
    vzf.check_6_disjoint_2mode_p_neg()
    vzf.check_7_symmetric_planar_positive_examples()


def test_negative_control_range_thresholds() -> None:
    """Adversarial negative control: verify Range I fails past 4*sqrt(3)-6 and Range II fails below 2-4/pi."""
    # Range I polynomial 12 - 12p - p^2 < 0 at p = 93/100 > 4*sqrt(3) - 6
    p_hi = Fraction(93, 100)
    assert 12 - 12 * p_hi - p_hi * p_hi < 0

    # Range II margin 4/pi - (2 - p) < 0 at p = 72/100 < 2 - 4/pi
    p_lo = Fraction(72, 100)
    flint.ctx.dps = 50
    margin_lo = flint.arb(4) / flint.arb.pi() - (flint.arb(2) - vzf.arb_q(p_lo))
    assert bool(margin_lo < flint.arb(0))


def test_negative_control_dropping_symmetry_breaks_planar_bm() -> None:
    """Adversarial negative control: dropping origin-symmetry breaks S_p((K-K)/2) >= S_p(K)
    even though the exact same 6-gon satisfies classical Brunn-Minkowski at p=0 and p=1."""
    _, ws, hs, area_K, ws_sym, hs_sym, area_sym = vzf.build_pyth_6gon(
        100, Fraction(1, 50), Fraction(9, 10), Fraction(9, 10)
    )
    # At p = 0: S_0(K) = 2 * area(K) <= 2 * area((K-K)/2) = S_0((K-K)/2) (TRUE!)
    assert area_K < area_sym
    # At p = 1: S_1(K) = perimeter(K) == perimeter((K-K)/2) = S_1((K-K)/2) (EXACT EQUALITY!)
    assert sum(ws) == sum(ws_sym)
    # At p = 1/2: S_{1/2}(K) > S_{1/2}((K-K)/2) (STRICT VIOLATION!)
    flint.ctx.dps = 50
    half = flint.arb(1) / flint.arb(2)
    sK = sum(vzf.arb_q(w) * (vzf.arb_q(h) ** half) for w, h in zip(ws, hs))
    sS = sum(vzf.arb_q(w) * (vzf.arb_q(h) ** half) for w, h in zip(ws_sym, hs_sym))
    assert bool(sK > sS)


@pytest.mark.parametrize("p", [-2.05, 1.05, 1.5])
def test_negative_control_box_hessian_outside_interval(p: float) -> None:
    """Adversarial negative control: Box Hessian M(mu, p) has strictly negative eigenvalue outside [-2, 1]."""
    n = 4
    mu = np.array([0.5, 0.5, 0.0, 0.0])
    H = np.eye(n) - p * (p + 1.0) * np.diag(mu) + (p ** 2) * np.outer(mu, mu)
    c = 1.0 - p * mu
    M = (n - p) * H - np.outer(c, c)
    w = np.array([1.0, -1.0, 0.0, 0.0])
    val = float(w @ (M @ w))
    assert val < -1e-2


@pytest.mark.parametrize("p", [-2.0, -1.0, 0.0, 0.5, 1.0])
def test_positive_control_box_hessian_inside_interval(p: float) -> None:
    """Positive control: Box Hessian M(mu, p) is PSD on random simplex points for all p in [-2, 1]."""
    rng = np.random.default_rng(2026)
    for n in [2, 3, 5]:
        for _ in range(40):
            mu = rng.dirichlet(np.full(n, 0.3))
            H = np.eye(n) - p * (p + 1.0) * np.diag(mu) + (p ** 2) * np.outer(mu, mu)
            c = 1.0 - p * mu
            M = (n - p) * H - np.outer(c, c)
            min_eig = float(np.linalg.eigvalsh(M)[0])
            assert min_eig >= -1e-12


def test_dilation_equality_rigidity_planar_symmetric() -> None:
    """Verify exact equality for dilates L = lam * K and strict deficit for non-dilates at p = 1/2."""
    p = Fraction(1, 2)
    flint.ctx.dps = 50
    one_m_p = vzf.arb_q(1 - p)
    exp_inv = flint.arb(1) / (flint.arb(2) - vzf.arb_q(p))
    # Dilate K = [-2, 2] x [-1, 1], L = 3 * K
    sK = flint.arb(4) * (flint.arb(2) ** one_m_p + flint.arb(2))
    sL = flint.arb(4) * ((flint.arb(6) ** one_m_p) * flint.arb(3) + flint.arb(6) * (flint.arb(3) ** one_m_p))
    sKL = flint.arb(4) * ((flint.arb(8) ** one_m_p) * flint.arb(4) + flint.arb(8) * (flint.arb(4) ** one_m_p))
    diff = abs(sKL ** exp_inv - (sK ** exp_inv + sL ** exp_inv))
    assert bool(diff < vzf.arb_q(Fraction(1, 10**30)))
    # Non-dilate: K = [-2, 2] x [-1, 1], L = [-1, 1] x [-2, 2] -> strictly positive deficit
    sL_nd = sK
    sKL_nd = flint.arb(8) * (flint.arb(3) ** (flint.arb(2) - vzf.arb_q(p)))
    assert bool(sKL_nd ** exp_inv > sK ** exp_inv + sL_nd ** exp_inv + vzf.arb_q(Fraction(1, 10)))