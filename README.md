# Brunn-Minkowski Inequality for $L_p$ Surface Area

Companion verification repository for:

**Complete Planar Resolution and All-Dimension Phase Classification for the Brunn-Minkowski Inequality for $L_p$ Surface Area**
Author: Lluis Eriksson (December 2026)

## Main Results Verified

For Lutwak's total $L_p$ surface area $S_p(K) = \int_{\mathbb{S}^{n-1}} h_K(u)^{1-p}\,dS_K(u)$, we resolve the Brunn-Minkowski inequality
$S_p(K + L)^{1/(n-p)} \ge S_p(K)^{1/(n-p)} + S_p(L)^{1/(n-p)}$ (AIM Problem List `symconvgeomineq`, Problem 1.3) across four natural classes:

1. **Origin-symmetric planar bodies ($\mathcal{K}_e^2$, all $p \in [0, 1]$):** Global proof, explicit scale-invariant quantitative $L^2$ stability bound surviving smooth approximation, and equality characterization ($L = \lambda K$ for $p \in [0, 1)$) without smoothness assumptions, via two overlapping second-variation bounds ($[0, 4\sqrt{3}-6]$ and $[2 - 4/\pi, 1]$).
2. **General origin-containing bodies ($\mathcal{K}_0^n$, all $n \ge 2$):** Complete refutation for every $p \in (0, 1)$ (even Minkowski symmetrization $S_p((K-K)/2) \ge S_p(K)$ fails), giving exact classification $p \in \{0, 1\}$. Includes both an analytic odd-perturbation proof on thin ellipses (lifted to $n \ge 3$) and explicit rational-vertex Pythagorean 6-gon and hexagonal prism counterexamples.
3. **Axis-aligned origin-symmetric boxes ($\mathcal{B}_e^n$, all $n \ge 2$):** Exact classification $p \in [-2, 1]$ via a matrix-determinant-lemma factorization of the log-Hessian, with strict inequality away from dilates for $p \in [-2, 1)$ and $(p = 1, n \ge 3)$.
4. **Origin-symmetric bodies outside $[0, 1]$ ($\mathcal{K}_e^n$, all $n \ge 2$):** Complete refutation for every $p \in (-\infty, 0) \cup (1, n)$ via a disjoint-support two-mode construction on thin ellipses lifted via thin cylinders $K_\pm \times [-R, R]^{n-2}$ ($R \to 0^+$). In particular, the inequality holds on $\mathcal{K}_e^2$ if and only if $p \in [0, 1]$.

The remaining open case is pairs $(K, L) \in \mathcal{K}_e^n \times \mathcal{K}_e^n$ not both in $\mathcal{B}_e^n$, for $n \ge 3$ and $p \in (0, 1)$.

## Verification Layers

- **Layer 1 (`verify/verify_zero_float.py`):** Zero-float exact-Q (`fractions.Fraction`) and rigorous FLINT-Arb ball-arithmetic verifier (AST `(0, 0, 0)`, 7 certificate suites).
- **Layer 2 (`verify/hp_check.py`):** Independent 50-digit `mpmath` numerical verification (5 suites).
- **Layer 3 (`tests/test_all.py`):** `pytest -W error` suite (13 tests) including the AST `(0, 0, 0)` gate and adversarial negative controls.
- **Layer 4 (`lean/LpSurfaceAreaBM.lean`):** Lean 4.36.0 `Init`-only formalization (21 theorems, `-DwarningAsError=true`, 0 `sorry`/`admit`/`native_decide`, axioms strictly contained in `{propext, Quot.sound}`).
- **Layer 5 (`paper/main.tex`, `paper/main.pdf`):** Complete self-contained LaTeX manuscript (0 warnings/overfull/underfull).

## Reproducing Locally

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -W error -v
cd lean && lake build
```
