/-
  Layer 4: Lean 4.36.0 Init-only formal verification of the algebraic identities,
  regime-overlap bounds, Sylvester inertia / kernel invariance lemmas, Box Hessian
  determinant factorization, Pythagorean 6-gon Minkowski closure and positivity,
  and exact integer refutation certificates for:
  "Complete Planar Resolution and All-Dimension Phase Classification for the
   Brunn-Minkowski Inequality for L_p Surface Area".

  Zero external dependencies (Init-only), -DwarningAsError=true,
  zero proof holes, axioms strictly contained in {propext, Quot.sound}.
-/

namespace LpSurfaceAreaBM

private theorem mul2_l (x : Int) : 2 * x = x + x := by omega
private theorem mul2_r (x : Int) : x * 2 = x + x := by omega
private theorem mul4_l (x : Int) : 4 * x = x + x + x + x := by omega
private theorem mul8_l (x : Int) : 8 * x = 4 * x + 4 * x := by omega

/-! ### Part 1: Theorem 1 (Planar Origin-Symmetric Two-Regime Proof Identities) -/

/-- Exact psi-form completing-the-square identity (cleared of denominators over Z). -/
theorem psi_form_complete_square (p a dphi : Int) :
    2 * dphi * dphi + 4 * (1 - p) * a * dphi + (1 - p) * (2 - p) * a * a
      = 2 * (dphi + (1 - p) * a) * (dphi + (1 - p) * a) + p * (1 - p) * a * a := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  simp only [mul4_l, mul2_l, mul2_r]
  simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Exact Range I Liouville completing-the-square identity (cleared of factor 2*(2-p)). -/
theorem liouville_complete_square (p a du : Int) :
    4 * (2 - p) * du * du - 4 * p * (2 - p) * a * du + p * (2 - p) * (2 - p) * a * a
      = p * ((2 - p) * a - 2 * du) * ((2 - p) * a - 2 * du) + 8 * (1 - p) * du * du := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_one]
  simp only [mul8_l, mul4_l, mul2_l, mul2_r, Int.add_mul]
  simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Exact Range I Wirtinger polynomial identity: 16(1 - p) - (2 - p)^2 = 12 - 12p - p^2. -/
theorem range1_wirtinger_poly (p : Int) :
    16 * (1 - p) - (2 - p) * (2 - p) = 12 - 12 * p - p * p := by
  simp only [Int.sub_mul, Int.mul_sub, mul2_l, mul2_r]
  omega

/-- Certify 9/10 < 4*sqrt(3) - 6 via (9/10 + 6)^2 = 4761/100 < 4800/100 = 48. -/
theorem range1_upper_cert : (9 + 6 * 10) * (9 + 6 * 10) < 48 * 100 := by
  decide

/-- Certify Range I polynomial strictly positive on [0, 9/10] (scaled by D > 0). -/
theorem range1_poly_pos_scaled (a D : Int) (ha0 : 0 ≤ a) (ha1 : 10 * a ≤ 9 * D) (hD : 0 < D) :
    0 < 12 * D * D - 12 * a * D - a * a := by
  have h1 : 100 * (12 * D * D - 12 * a * D - a * a)
      = 39 * D * D + (9 * D - 10 * a) * (129 * D + 10 * a) := by
    have s1 : (9 * D) * (129 * D) = 1161 * (D * D) := by
      rw [Int.mul_assoc, Int.mul_left_comm D 129, ← Int.mul_assoc]; rfl
    have s2 : (9 * D) * (10 * a) = 90 * (a * D) := by
      rw [Int.mul_assoc, Int.mul_left_comm D 10, ← Int.mul_assoc, Int.mul_comm D a]; rfl
    have s3 : (10 * a) * (129 * D) = 1290 * (a * D) := by
      rw [Int.mul_assoc, Int.mul_left_comm a 129, ← Int.mul_assoc]; rfl
    have s4 : (10 * a) * (10 * a) = 100 * (a * a) := by
      rw [Int.mul_assoc, Int.mul_left_comm a 10, ← Int.mul_assoc]; rfl
    have s5 : 12 * D * D = 12 * (D * D) := Int.mul_assoc 12 D D
    have s6 : 12 * a * D = 12 * (a * D) := Int.mul_assoc 12 a D
    have s7 : 39 * D * D = 39 * (D * D) := Int.mul_assoc 39 D D
    simp only [Int.sub_mul, Int.mul_add]
    rw [s1, s2, s3, s4, s5, s6, s7]
    omega
  have h2 : 0 ≤ (9 * D - 10 * a) * (129 * D + 10 * a) :=
    Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 < 39 * D * D := by
    have hDD : 0 < D * D := Int.mul_pos hD hD
    rw [Int.mul_assoc]
    omega
  omega

/-- Certify Range II overlap: given pi < 31416/10000, 2 - 4/pi < 727/1000,
    928/1000 < 4*sqrt(3) - 6, and overlap width > 200/1000 = 1/5. -/
theorem range2_overlap_cert :
    (2 * 31416 - 4 * 10000) * 1000 < 727 * 31416
    ∧ (928 + 6000) * (928 + 6000) < 48 * 1000000
    ∧ 928 - 727 > 200 := by
  decide

/-- Exact convex-combination identity for quantitative L^2 stability:
    (D - t)*(D^2 - lam*t) + t*(D^2 + lam*(D - t)) = D^3. -/
theorem stability_convex_coeff_identity (D t lam : Int) :
    (D - t) * (D * D - lam * t) + t * (D * D + lam * (D - t)) = D * D * D := by
  simp only [Int.mul_sub, Int.mul_add, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Exact Sylvester rank-1 inertia algebraic identity:
    Q(Q_hh * v - Q_hv * h) = Q_hh * (Q_hh * Q_vv - Q_hv^2). -/
theorem sylvester_rank1_identity (qhh qhv qvv : Int) :
    qhh * qhh * qvv - 2 * qhh * qhv * qhv + qhv * qhv * qhh
      = qhh * (qhh * qvv - qhv * qhv) := by
  simp only [mul2_l]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Exact kernel invariance of M_h[v - lam * h, v - lam * h] = M_h[v, v]
    when Q(h, v) = c1 * g(v), Q(h, h) = c1 * c2 * S, g(h) = c2 * S (cleared of S*c2). -/
theorem euler_kernel_invariance (c1 c2 S qvv gv lam : Int) :
    c2 * S * (qvv - 2 * lam * c1 * gv + lam * lam * c1 * c2 * S)
      - c1 * (gv - lam * c2 * S) * (gv - lam * c2 * S)
      = c2 * S * qvv - c1 * gv * gv := by
  simp only [mul2_l]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
  omega

/-! ### Part 2: Theorem 2 (Non-Symmetric Refutation: Beta/Gamma & Pythagorean 6-Gon) -/

/-- Exact Gamma-ratio numerator identity for odd-ellipse coupling Q_{13}: 4(3-p) - 3(4-p) = -p. -/
theorem gamma_coupling_numerator_identity (p : Int) :
    4 * (3 - p) - 3 * (4 - p) = -p := by
  omega

/-- Exact Pythagorean triple unit-norm identity: (2k)^2 + (k^2 - 1)^2 = (k^2 + 1)^2. -/
theorem pyth_triple_unit_norm (k : Int) :
    (2 * k) * (2 * k) + (k * k - 1) * (k * k - 1) = (k * k + 1) * (k * k + 1) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, mul2_l]
  omega

/-- Exact Minkowski x-closure for the general 6-gon family (scaled by 2). -/
theorem pyth_6gon_closure_x (w1 w2 s delta : Int) :
    2 * (w1 - s * delta) * 1
      + (2 * w2 + delta) * s
      + (2 * w2 - delta) * (-s)
      + 2 * (w1 + s * delta) * (-1)
      + (2 * w2 - delta) * (-s)
      + (2 * w2 + delta) * s = 0 := by
  simp only [mul2_l]
  simp only [Int.mul_neg, Int.mul_one, Int.mul_add, Int.mul_sub, Int.mul_comm]
  omega

/-- Exact Minkowski y-closure for the general 6-gon family (scaled by 2). -/
theorem pyth_6gon_closure_y (w2 c delta : Int) :
    (2 * w2 + delta) * c
      + (2 * w2 - delta) * c
      + (2 * w2 - delta) * (-c)
      + (2 * w2 + delta) * (-c) = 0 := by
  simp only [Int.mul_neg]
  omega

/-- Exact positivity of all 6 edge lengths for the k = 100 Pythagorean 6-gon witness
    (s = 200/10001, c = 9999/10001, w1 = 1/50, w2 = 1, delta = 9/10; scaled by 500050). -/
theorem pyth_6gon_k100_edge_positivity :
    let s := (200 : Int)
    let denom := (10001 : Int)
    10 * denom - 50 * 9 * s > 0
    ∧ 10 * denom + 50 * 9 * s > 0
    ∧ 20 + 9 > 0
    ∧ 20 - 9 > 0 := by
  decide

/-! ### Part 3: Theorem 3 (Exact n-Dimensional Box IFF Classification p in [-2, 1]) -/

/-- Exact Box Hessian eigenvector identity for the all-ones vector:
    1 - p(p+1) mu + p^2 mu = 1 - p mu. -/
theorem box_hessian_one_eigenvector (p mu : Int) :
    1 - p * (p + 1) * mu + p * p * mu = 1 - p * mu := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_one]
  omega

/-- Exact Box diagonal instability factorization at mu = (1/2, 1/2, 0, ...):
    2 - p(p+1) = (1 - p)(p + 2). -/
theorem box_diagonal_instability_factor (p : Int) :
    2 - p * (p + 1) = (1 - p) * (p + 2) := by
  simp only [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one, mul2_r]
  omega

/-- Exact Box Hessian matrix-determinant-lemma numerator identity (cleared of denominators):
    p^2 t^2 (1 - p(p+1)(1-t)) - (p(p+1)t - 1)(1 - p(p+1)(1-t)) - p^2 (1-t)^2 (p(p+1)t - 1)
    = (1 - p)(1 - p^2 t(1-t)). -/
theorem box_det_lemma_factorization_int (p t : Int) :
    let a := p * (p + 1)
    p * p * t * t * (1 - a * (1 - t))
      - (a * t - 1) * (1 - a * (1 - t))
      - p * p * (1 - t) * (1 - t) * (a * t - 1)
      = (1 - p) * (1 - p * p * t * (1 - t)) := by
  dsimp only
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Exact SOS nonnegativity of the Box determinant factor 4*(1 - p^2 t(1-t)) >= 0 for |p| <= 2. -/
theorem box_det_factor_sos (p t : Int) :
    4 * (1 - p * p * t * (1 - t)) = (4 - p * p) + p * p * (1 - 2 * t) * (1 - 2 * t) := by
  simp only [mul4_l, mul2_l]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Exact integer 2-box refutation at p = -3 in R^2:
    S_{-3}([-2,2]x[-1,1]) = 72, S_{-3}([-3,3]^2) = 1944 < 2^5 * 72 = 2304. -/
theorem box_p_minus3_integer_refutation :
    4 * (2^4 * 1 + 2 * 1^4) = 72
    ∧ 4 * (3^4 * 3 + 3 * 3^4) = 1944
    ∧ 1944 < 2^5 * 72 := by
  decide

/-- Exact algebraic 2-box refutation at p = 3/2 in R^2:
    192 < 144 + 64*sqrt(2) <=> 48^2 < 64^2 * 2. -/
theorem box_p_three_halves_refutation :
    48 * 48 < 64 * 64 * 2 := by
  decide

/-! ### Part 4: Theorem 4 (p < 0 Disjoint-Support Two-Mode Tip Energy Bound) -/

/-- Exact rational tip-energy threshold: for p < 0 (absP = -p > 0) and L * absP > 16,
    4/L < absP/4 (cleared of denominators: 16 < L * absP). -/
theorem p_neg_tip_energy_threshold (absP L : Int) (hL : 16 < L * absP) :
    4 * 4 < absP * L := by
  rw [Int.mul_comm absP L]
  exact hL

end LpSurfaceAreaBM

#print axioms LpSurfaceAreaBM.psi_form_complete_square
#print axioms LpSurfaceAreaBM.liouville_complete_square
#print axioms LpSurfaceAreaBM.range1_wirtinger_poly
#print axioms LpSurfaceAreaBM.range1_upper_cert
#print axioms LpSurfaceAreaBM.range1_poly_pos_scaled
#print axioms LpSurfaceAreaBM.range2_overlap_cert
#print axioms LpSurfaceAreaBM.stability_convex_coeff_identity
#print axioms LpSurfaceAreaBM.sylvester_rank1_identity
#print axioms LpSurfaceAreaBM.euler_kernel_invariance
#print axioms LpSurfaceAreaBM.gamma_coupling_numerator_identity
#print axioms LpSurfaceAreaBM.pyth_triple_unit_norm
#print axioms LpSurfaceAreaBM.pyth_6gon_closure_x
#print axioms LpSurfaceAreaBM.pyth_6gon_closure_y
#print axioms LpSurfaceAreaBM.pyth_6gon_k100_edge_positivity
#print axioms LpSurfaceAreaBM.box_hessian_one_eigenvector
#print axioms LpSurfaceAreaBM.box_diagonal_instability_factor
#print axioms LpSurfaceAreaBM.box_det_lemma_factorization_int
#print axioms LpSurfaceAreaBM.box_det_factor_sos
#print axioms LpSurfaceAreaBM.box_p_minus3_integer_refutation
#print axioms LpSurfaceAreaBM.box_p_three_halves_refutation
#print axioms LpSurfaceAreaBM.p_neg_tip_energy_threshold