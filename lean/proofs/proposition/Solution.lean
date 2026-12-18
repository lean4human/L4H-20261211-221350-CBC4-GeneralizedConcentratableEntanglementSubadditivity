import Mathlib
import Target

open ComplexOrder MatrixOrder

private lemma scalar_convex_step {x y z K : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz0 : 0 ≤ z) (hK : 1 < K) (hsum : x + y ≤ 1 + z) :
    x ^ K + y ^ K ≤ 1 + z ^ K := by
  have hK1 : (1 : ℝ) ≤ K := le_of_lt hK
  have hK0 : (0 : ℝ) ≤ K := by linarith
  by_cases hxy : x + y ≤ 1
  · have hxK : x ^ K ≤ x := by
      calc x ^ K ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 (by norm_num) hK1
        _ = x := Real.rpow_one x
    have hyK : y ^ K ≤ y := by
      calc y ^ K ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hy0 hy1 (by norm_num) hK1
        _ = y := Real.rpow_one y
    have hzK : 0 ≤ z ^ K := Real.rpow_nonneg hz0 K
    linarith
  · push Not at hxy
    set w : ℝ := x + y - 1 with hw_def
    have hw0 : 0 < w := by linarith
    have hwz : w ≤ z := by linarith
    have hwx : w ≤ x := by linarith
    have hwy : w ≤ y := by linarith
    have hw1 : w ≤ 1 := by linarith
    have hwK : w ^ K ≤ z ^ K := Real.rpow_le_rpow (le_of_lt hw0) hwz hK0
    by_cases hweq : w = 1
    · have hxeq : x = 1 := by linarith
      have hyeq : y = 1 := by linarith
      rw [hxeq, hyeq, Real.one_rpow]
      have : (1 : ℝ) ≤ z ^ K := by
        calc (1 : ℝ) = w ^ K := by rw [hweq, Real.one_rpow]
          _ ≤ z ^ K := hwK
      linarith
    · have hwlt : w < 1 := lt_of_le_of_ne hw1 hweq
      have h1w : 0 < 1 - w := by linarith
      set θ : ℝ := (x - w) / (1 - w)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt h1w)
      have hθ1 : θ ≤ 1 := (div_le_one h1w).2 (by linarith)
      have h1θ0 : 0 ≤ 1 - θ := by linarith
      have hx_eq : θ * 1 + (1 - θ) * w = x := by
        dsimp [θ]
        field_simp [ne_of_gt h1w]
        ring
      have hy_eq : (1 - θ) * 1 + θ * w = y := by
        dsimp [θ]
        field_simp [ne_of_gt h1w]
        linarith
      have hconv := convexOn_rpow hK1
      have hmem1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
      have hmemw : w ∈ Set.Ici (0 : ℝ) := le_of_lt hw0
      have hcx : x ^ K ≤ θ * (1 : ℝ) ^ K + (1 - θ) * w ^ K := by
        have h := hconv.2 hmem1 hmemw hθ0 h1θ0 (by ring)
        rw [← hx_eq]
        simpa [smul_eq_mul] using h
      have hcy : y ^ K ≤ (1 - θ) * (1 : ℝ) ^ K + θ * w ^ K := by
        have h := hconv.2 hmem1 hmemw h1θ0 hθ0 (by ring)
        rw [← hy_eq]
        simpa [smul_eq_mul] using h
      rw [Real.one_rpow] at hcx hcy
      linarith

private lemma trace_mul_unitary_diag {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (U : Matrix ι κ ℂ) (V : Matrix ι μ ℂ) (a : κ → ℝ) (b : μ → ℝ) :
    (Matrix.trace ((U * Matrix.diagonal (fun k => (a k : ℂ)) * U.conjTranspose) *
      (V * Matrix.diagonal (fun m => (b m : ℂ)) * V.conjTranspose))).re =
    ∑ k : κ, ∑ m : μ, a k * b m * ‖(U.conjTranspose * V) k m‖ ^ 2 := by
  have h1 : Matrix.trace ((U * Matrix.diagonal (fun k => (a k : ℂ)) * U.conjTranspose) *
      (V * Matrix.diagonal (fun m => (b m : ℂ)) * V.conjTranspose)) =
      Matrix.trace (Matrix.diagonal (fun k => (a k : ℂ)) * (U.conjTranspose * V) *
        Matrix.diagonal (fun m => (b m : ℂ)) * (U.conjTranspose * V).conjTranspose) := by
    have hmul : (U * Matrix.diagonal (fun k => (a k : ℂ)) * U.conjTranspose) *
        (V * Matrix.diagonal (fun m => (b m : ℂ)) * V.conjTranspose) =
        U * (Matrix.diagonal (fun k => (a k : ℂ)) * (U.conjTranspose * V) *
          Matrix.diagonal (fun m => (b m : ℂ)) * V.conjTranspose) := by
      simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h1]
  set W : Matrix κ μ ℂ := U.conjTranspose * V
  have htr : Matrix.trace (Matrix.diagonal (fun k => (a k : ℂ)) * W *
      Matrix.diagonal (fun m => (b m : ℂ)) * W.conjTranspose) =
      ∑ k : κ, ∑ m : μ, ((a k * b m * ‖W k m‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    trans ∑ m : μ, (a k : ℂ) * W k m * (b m : ℂ) * star (W k m)
    · refine Finset.sum_congr rfl fun m _ => ?_
      simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
    · refine Finset.sum_congr rfl fun m _ => ?_
      have hnorm : W k m * star (W k m) = ((‖W k m‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast at hnorm ⊢
      linear_combination (a k : ℂ) * (b m : ℂ) * hnorm
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact Complex.ofReal_re _

private lemma unitary_row_norm_sq {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (U : Matrix ι κ ℂ) (V : Matrix ι μ ℂ)
    (hU : U.conjTranspose * U = 1) (hV : V * V.conjTranspose = 1) (k : κ) :
    ∑ m : μ, ‖(U.conjTranspose * V) k m‖ ^ 2 = 1 := by
  set W : Matrix κ μ ℂ := U.conjTranspose * V
  have hWW : W * W.conjTranspose = 1 := by
    dsimp [W]
    calc (U.conjTranspose * V) * (U.conjTranspose * V).conjTranspose
        = U.conjTranspose * (V * V.conjTranspose) * U := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = U.conjTranspose * U := by rw [hV, Matrix.mul_one]
      _ = 1 := hU
  have hkk : (W * W.conjTranspose) k k = 1 := by rw [hWW, Matrix.one_apply_eq]
  have hre : ((W * W.conjTranspose) k k).re = 1 := by rw [hkk]; simp
  rw [← hre, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

private lemma unitary_col_norm_sq {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (U : Matrix ι κ ℂ) (V : Matrix ι μ ℂ)
    (hU : U * U.conjTranspose = 1) (hV : V.conjTranspose * V = 1) (m : μ) :
    ∑ k : κ, ‖(U.conjTranspose * V) k m‖ ^ 2 = 1 := by
  set W : Matrix κ μ ℂ := U.conjTranspose * V
  have hWW : W.conjTranspose * W = 1 := by
    dsimp [W]
    calc (U.conjTranspose * V).conjTranspose * (U.conjTranspose * V)
        = V.conjTranspose * (U * U.conjTranspose) * V := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = V.conjTranspose * V := by rw [hU, Matrix.mul_one]
      _ = 1 := hV
  have hmm : (W.conjTranspose * W) m m = 1 := by rw [hWW, Matrix.one_apply_eq]
  have hre : ((W.conjTranspose * W) m m).re = 1 := by rw [hmm]; simp
  rw [← hre, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma holder_unitary_diag {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (U : Matrix ι κ ℂ) (V : Matrix ι μ ℂ)
    (hU1 : U.conjTranspose * U = 1) (hU2 : U * U.conjTranspose = 1)
    (hV1 : V.conjTranspose * V = 1) (hV2 : V * V.conjTranspose = 1)
    (a : κ → ℝ) (b : μ → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ m, 0 ≤ b m)
    {q : ℝ} (hq : 1 < q)
    (hsa : 0 < ∑ k : κ, a k ^ q)
    (hsb : ∑ m : μ, b m ^ (q / (q - 1)) = 1) :
    (Matrix.trace ((U * Matrix.diagonal (fun k => (a k : ℂ)) * U.conjTranspose) *
      (V * Matrix.diagonal (fun m => (b m : ℂ)) * V.conjTranspose))).re ≤
    (∑ k : κ, a k ^ q) ^ (1 / q) := by
  rw [trace_mul_unitary_diag]
  set p : ℝ := q / (q - 1)
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hp0 : 0 < p := div_pos hq0 hq1
  have hinv : 1 / q + 1 / p = 1 := by
    dsimp [p]
    field_simp [ne_of_gt hq0, ne_of_gt hq1]
    ring
  set c : ℝ := (∑ k : κ, a k ^ q) ^ (1 / q)
  have hc0 : 0 < c := Real.rpow_pos_of_pos hsa (1 / q)
  have hcq : c ^ q = ∑ k : κ, a k ^ q := by
    dsimp [c]
    rw [← Real.rpow_mul (le_of_lt hsa), one_div_mul_cancel (ne_of_gt hq0), Real.rpow_one]
  suffices hdiv : ∑ k : κ, ∑ m : μ, (a k / c) * b m * ‖(U.conjTranspose * V) k m‖ ^ 2 ≤ 1 by
    have hmul : (∑ k : κ, ∑ m : μ, a k * b m * ‖(U.conjTranspose * V) k m‖ ^ 2) / c =
        ∑ k : κ, ∑ m : μ, (a k / c) * b m * ‖(U.conjTranspose * V) k m‖ ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    exact (div_le_one hc0).1 (hmul.symm ▸ hdiv)
  have hterm : ∀ k m, (a k / c) * b m ≤ (1 / q) * (a k / c) ^ q + (1 / p) * b m ^ p := by
    intro k m
    have hak : 0 ≤ a k / c := div_nonneg (ha k) (le_of_lt hc0)
    have hbm : 0 ≤ b m := hb m
    have h1 := Real.geom_mean_le_arith_mean2_weighted
      (le_of_lt (one_div_pos.2 hq0)) (le_of_lt (one_div_pos.2 hp0))
      (Real.rpow_nonneg hak q) (Real.rpow_nonneg hbm p) hinv
    have ha1 : ((a k / c) ^ q) ^ (1 / q) = a k / c := by
      rw [← Real.rpow_mul hak, mul_one_div_cancel (ne_of_gt hq0), Real.rpow_one]
    have hb1 : (b m ^ p) ^ (1 / p) = b m := by
      rw [← Real.rpow_mul hbm, mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
    rwa [ha1, hb1] at h1
  calc ∑ k : κ, ∑ m : μ, (a k / c) * b m * ‖(U.conjTranspose * V) k m‖ ^ 2
      ≤ ∑ k : κ, ∑ m : μ, ((1 / q) * (a k / c) ^ q + (1 / p) * b m ^ p) *
          ‖(U.conjTranspose * V) k m‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun m _ => ?_
        exact mul_le_mul_of_nonneg_right (hterm k m) (sq_nonneg _)
    _ = (1 / q) * (∑ k : κ, (a k / c) ^ q * ∑ m : μ, ‖(U.conjTranspose * V) k m‖ ^ 2) +
        (1 / p) * (∑ m : μ, b m ^ p * ∑ k : κ, ‖(U.conjTranspose * V) k m‖ ^ 2) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        congr 1
        rw [Finset.sum_comm]
    _ = (1 / q) * (∑ k : κ, (a k / c) ^ q) + (1 / p) * (∑ m : μ, b m ^ p) := by
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [unitary_row_norm_sq U V hU1 hV2 k, mul_one]
        · congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [unitary_col_norm_sq U V hU2 hV1 m, mul_one]
    _ = (1 / q) * 1 + (1 / p) * 1 := by
        have haq : ∑ k : κ, (a k / c) ^ q = 1 := by
          have : ∀ k, (a k / c) ^ q = a k ^ q / c ^ q := fun k =>
            Real.div_rpow (ha k) (le_of_lt hc0) q
          simp_rw [this, ← Finset.sum_div, hcq]
          exact div_self (ne_of_gt hsa)
        rw [haq, hsb]
    _ = 1 := by linarith

private lemma kronecker_unitary_diag {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (UA : Matrix I I ℂ) (UB : Matrix J J ℂ) (d : I → ℝ) (e : J → ℝ) :
    Matrix.kroneckerMap (· * ·)
      (UA * Matrix.diagonal (fun i => (d i : ℂ)) * UA.conjTranspose)
      (UB * Matrix.diagonal (fun j => (e j : ℂ)) * UB.conjTranspose) =
    Matrix.kroneckerMap (· * ·) UA UB *
      Matrix.diagonal (fun p : I × J => ((d p.1 * e p.2 : ℝ) : ℂ)) *
      (Matrix.kroneckerMap (· * ·) UA UB).conjTranspose := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [star_mul']
  push_cast
  ring

private lemma kronecker_unitary_left {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (UA : Matrix I I ℂ) (UB : Matrix J J ℂ)
    (hA : UA.conjTranspose * UA = 1) (hB : UB.conjTranspose * UB = 1) :
    (Matrix.kroneckerMap (· * ·) UA UB).conjTranspose * Matrix.kroneckerMap (· * ·) UA UB = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  have h1 : (UA.conjTranspose * UA) i₁ i₂ = if i₁ = i₂ then 1 else 0 := by
    rw [hA, Matrix.one_apply]
  have h2 : (UB.conjTranspose * UB) j₁ j₂ = if j₁ = j₂ then 1 else 0 := by
    rw [hB, Matrix.one_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h1 h2
  have hprod : (∑ i : I, ∑ j : J, star (UA i i₁ * UB j j₁) * (UA i i₂ * UB j j₂)) =
      (∑ i : I, star (UA i i₁) * UA i i₂) * (∑ j : J, star (UB j j₁) * UB j j₂) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [star_mul']
    ring
  rw [hprod, h1, h2]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]

private lemma kronecker_unitary_right {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (UA : Matrix I I ℂ) (UB : Matrix J J ℂ)
    (hA : UA * UA.conjTranspose = 1) (hB : UB * UB.conjTranspose = 1) :
    Matrix.kroneckerMap (· * ·) UA UB * (Matrix.kroneckerMap (· * ·) UA UB).conjTranspose = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  have h1 : (UA * UA.conjTranspose) i₁ i₂ = if i₁ = i₂ then 1 else 0 := by
    rw [hA, Matrix.one_apply]
  have h2 : (UB * UB.conjTranspose) j₁ j₂ = if j₁ = j₂ then 1 else 0 := by
    rw [hB, Matrix.one_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h1 h2
  have hprod : (∑ i : I, ∑ j : J, (UA i₁ i * UB j₁ j) * star (UA i₂ i * UB j₂ j)) =
      (∑ i : I, UA i₁ i * star (UA i₂ i)) * (∑ j : J, UB j₁ j * star (UB j₂ j)) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [star_mul']
    ring
  rw [hprod, h1, h2]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]

private lemma kronecker_identity {I J : Type*} [DecidableEq I] [DecidableEq J]
    (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    Matrix.kroneckerMap (· * ·) X (1 : Matrix J J ℂ) +
      Matrix.kroneckerMap (· * ·) (1 : Matrix I I ℂ) Y -
      Matrix.kroneckerMap (· * ·) (1 : Matrix I I ℂ) (1 : Matrix J J ℂ) =
    Matrix.kroneckerMap (· * ·) X Y -
      Matrix.kroneckerMap (· * ·) (1 - X) (1 - Y) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
  ring

private lemma trace_mul_kron_one_right {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix (I × J) (I × J) ℂ) (X : Matrix I I ℂ) :
    Matrix.trace (A * Matrix.kroneckerMap (· * ·) X (1 : Matrix J J ℂ)) =
    Matrix.trace ((Matrix.of fun x y => ∑ j : J, A (x, j) (y, j)) * X) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type]
  trans ∑ i : I, ∑ j : J, ∑ i' : I, A (i, j) (i', j) * X i' i
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_mul]

private lemma trace_mul_kron_one_left {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (A : Matrix (I × J) (I × J) ℂ) (Y : Matrix J J ℂ) :
    Matrix.trace (A * Matrix.kroneckerMap (· * ·) (1 : Matrix I I ℂ) Y) =
    Matrix.trace ((Matrix.of fun u v => ∑ i : I, A (i, u) (i, v)) * Y) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  trans ∑ i : I, ∑ j' : J, A (i, j) (i, j') * Y j' j
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_mul]

private lemma trace_mul_kron_one_one {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix (I × J) (I × J) ℂ) :
    Matrix.trace (A * Matrix.kroneckerMap (· * ·) (1 : Matrix I I ℂ) (1 : Matrix J J ℂ)) =
    Matrix.trace A := by
  have h1 : Matrix.kroneckerMap (· * ·) (1 : Matrix I I ℂ) (1 : Matrix J J ℂ) = 1 := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  rw [h1, Matrix.mul_one]

private lemma sum_rpow_bounds {ι : Type*} [Fintype ι] {a : ι → ℝ} {K : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) (hK : 1 < K) :
    0 < ∑ i, a i ^ K ∧ ∑ i, a i ^ K ≤ 1 := by
  have hpos : 0 < ∑ i, a i ^ K := by
    have hex : ∃ i, 0 < a i := by
      by_contra h
      push Not at h
      have h0 : ∑ i, a i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i) (ha i)
      linarith
    rcases hex with ⟨i₀, hi₀⟩
    have hle : a i₀ ^ K ≤ ∑ i, a i ^ K :=
      Finset.single_le_sum (fun i _ => Real.rpow_nonneg (ha i) K) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi₀ K) hle
  have hle1 : ∑ i, a i ^ K ≤ 1 := by
    calc ∑ i, a i ^ K ≤ ∑ i, a i := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hai1 : a i ≤ 1 := by
            have hle : a i ≤ ∑ j, a j := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
            linarith
          calc a i ^ K ≤ a i ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge' (ha i) hai1 (by norm_num) (le_of_lt hK)
            _ = a i := Real.rpow_one (a i)
      _ = 1 := hsum
  exact ⟨hpos, hle1⟩

private lemma audenaert_ineq {I J κ : Type*} [Fintype I] [Fintype J] [Fintype κ]
    [DecidableEq I] [DecidableEq J] [DecidableEq κ]
    (A : Matrix (I × J) (I × J) ℂ)
    (UAB : Matrix (I × J) κ ℂ)
    (hUAB1 : UAB.conjTranspose * UAB = 1) (hUAB2 : UAB * UAB.conjTranspose = 1)
    (a : κ → ℝ) (ha : ∀ k, 0 ≤ a k) (hsum_a : ∑ k, a k = 1)
    (hA_eq : A = UAB * Matrix.diagonal (fun k => (a k : ℂ)) * UAB.conjTranspose)
    (UA : Matrix I I ℂ) (hUA1 : UA.conjTranspose * UA = 1) (hUA2 : UA * UA.conjTranspose = 1)
    (dA : I → ℝ) (hdA : ∀ i, 0 ≤ dA i) (hsum_dA : ∑ i, dA i = 1)
    (hρA_eq : (Matrix.of fun x y => ∑ j : J, A (x, j) (y, j)) =
      UA * Matrix.diagonal (fun i => (dA i : ℂ)) * UA.conjTranspose)
    (UB : Matrix J J ℂ) (hUB1 : UB.conjTranspose * UB = 1) (hUB2 : UB * UB.conjTranspose = 1)
    (dB : J → ℝ) (hdB : ∀ j, 0 ≤ dB j) (hsum_dB : ∑ j, dB j = 1)
    (hρB_eq : (Matrix.of fun u v => ∑ i : I, A (i, u) (i, v)) =
      UB * Matrix.diagonal (fun j => (dB j : ℂ)) * UB.conjTranspose)
    {K : ℝ} (hK : 1 < K) :
    (∑ i : I, dA i ^ K) + (∑ j : J, dB j ^ K) ≤ 1 + ∑ k : κ, a k ^ K := by
  have hK0 : 0 < K := by linarith
  have hK1 : 0 < K - 1 := by linarith
  set p : ℝ := K / (K - 1)
  have hp0 : 0 < p := div_pos hK0 hK1
  have hA_b := sum_rpow_bounds ha hsum_a hK
  have hdA_b := sum_rpow_bounds hdA hsum_dA hK
  have hdB_b := sum_rpow_bounds hdB hsum_dB hK
  set cA : ℝ := (∑ i : I, dA i ^ K) ^ (1 / K)
  set cB : ℝ := (∑ j : J, dB j ^ K) ^ (1 / K)
  set cAB : ℝ := (∑ k : κ, a k ^ K) ^ (1 / K)
  have hcA0 : 0 < cA := Real.rpow_pos_of_pos hdA_b.1 (1 / K)
  have hcB0 : 0 < cB := Real.rpow_pos_of_pos hdB_b.1 (1 / K)
  have hcAB0 : 0 < cAB := Real.rpow_pos_of_pos hA_b.1 (1 / K)
  have h1K0 : 0 ≤ 1 / K := le_of_lt (one_div_pos.2 hK0)
  have hcA1 : cA ≤ 1 := by
    calc cA ≤ (1 : ℝ) ^ (1 / K) := Real.rpow_le_rpow (le_of_lt hdA_b.1) hdA_b.2 h1K0
      _ = 1 := Real.one_rpow _
  have hcB1 : cB ≤ 1 := by
    calc cB ≤ (1 : ℝ) ^ (1 / K) := Real.rpow_le_rpow (le_of_lt hdB_b.1) hdB_b.2 h1K0
      _ = 1 := Real.one_rpow _
  have hcAK : cA ^ K = ∑ i : I, dA i ^ K := by
    dsimp [cA]
    rw [← Real.rpow_mul (le_of_lt hdA_b.1), one_div_mul_cancel (ne_of_gt hK0), Real.rpow_one]
  have hcBK : cB ^ K = ∑ j : J, dB j ^ K := by
    dsimp [cB]
    rw [← Real.rpow_mul (le_of_lt hdB_b.1), one_div_mul_cancel (ne_of_gt hK0), Real.rpow_one]
  have hcABK : cAB ^ K = ∑ k : κ, a k ^ K := by
    dsimp [cAB]
    rw [← Real.rpow_mul (le_of_lt hA_b.1), one_div_mul_cancel (ne_of_gt hK0), Real.rpow_one]
  suffices hnorm : cA + cB ≤ 1 + cAB by
    have h := scalar_convex_step (le_of_lt hcA0) hcA1 (le_of_lt hcB0) hcB1 (le_of_lt hcAB0) hK hnorm
    rwa [hcAK, hcBK, hcABK] at h
  set μ : I → ℝ := fun i => (dA i / cA) ^ (K - 1)
  set ν : J → ℝ := fun j => (dB j / cB) ^ (K - 1)
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => Real.rpow_nonneg (div_nonneg (hdA i) (le_of_lt hcA0)) _
  have hν0 : ∀ j, 0 ≤ ν j := fun j => Real.rpow_nonneg (div_nonneg (hdB j) (le_of_lt hcB0)) _
  have hμp : ∑ i : I, μ i ^ p = 1 := by
    have hterm : ∀ i, μ i ^ p = dA i ^ K / cA ^ K := by
      intro i
      dsimp [μ, p]
      rw [← Real.rpow_mul (div_nonneg (hdA i) (le_of_lt hcA0)),
        mul_div_cancel₀ K (ne_of_gt hK1), Real.div_rpow (hdA i) (le_of_lt hcA0)]
    simp_rw [hterm, ← Finset.sum_div, hcAK]
    exact div_self (ne_of_gt hdA_b.1)
  have hνp : ∑ j : J, ν j ^ p = 1 := by
    have hterm : ∀ j, ν j ^ p = dB j ^ K / cB ^ K := by
      intro j
      dsimp [ν, p]
      rw [← Real.rpow_mul (div_nonneg (hdB j) (le_of_lt hcB0)),
        mul_div_cancel₀ K (ne_of_gt hK1), Real.div_rpow (hdB j) (le_of_lt hcB0)]
    simp_rw [hterm, ← Finset.sum_div, hcBK]
    exact div_self (ne_of_gt hdB_b.1)
  have h1p0 : 0 ≤ 1 / p := le_of_lt (one_div_pos.2 hp0)
  have hμ1 : ∀ i, μ i ≤ 1 := by
    intro i
    have hle : μ i ^ p ≤ 1 := by
      calc μ i ^ p ≤ ∑ i' : I, μ i' ^ p :=
            Finset.single_le_sum (fun i' _ => Real.rpow_nonneg (hμ0 i') p) (Finset.mem_univ i)
        _ = 1 := hμp
    calc μ i = (μ i ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (hμ0 i), mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
      _ ≤ (1 : ℝ) ^ (1 / p) := Real.rpow_le_rpow (Real.rpow_nonneg (hμ0 i) p) hle h1p0
      _ = 1 := Real.one_rpow _
  have hν1 : ∀ j, ν j ≤ 1 := by
    intro j
    have hle : ν j ^ p ≤ 1 := by
      calc ν j ^ p ≤ ∑ j' : J, ν j' ^ p :=
            Finset.single_le_sum (fun j' _ => Real.rpow_nonneg (hν0 j') p) (Finset.mem_univ j)
        _ = 1 := hνp
    calc ν j = (ν j ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (hν0 j), mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
      _ ≤ (1 : ℝ) ^ (1 / p) := Real.rpow_le_rpow (Real.rpow_nonneg (hν0 j) p) hle h1p0
      _ = 1 := Real.one_rpow _
  set X : Matrix I I ℂ := UA * Matrix.diagonal (fun i => (μ i : ℂ)) * UA.conjTranspose
  set Y : Matrix J J ℂ := UB * Matrix.diagonal (fun j => (ν j : ℂ)) * UB.conjTranspose
  have h1X : (1 : Matrix I I ℂ) - X =
      UA * Matrix.diagonal (fun i => ((1 - μ i : ℝ) : ℂ)) * UA.conjTranspose := by
    have h1eq : (1 : Matrix I I ℂ) = UA * Matrix.diagonal (fun _ : I => (1 : ℂ)) * UA.conjTranspose := by
      simp [Matrix.diagonal_one, hUA2]
    rw [h1eq]
    dsimp [X]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i₁ i₂
    by_cases h : i₁ = i₂ <;> simp [h]
  have h1Y : (1 : Matrix J J ℂ) - Y =
      UB * Matrix.diagonal (fun j => ((1 - ν j : ℝ) : ℂ)) * UB.conjTranspose := by
    have h1eq : (1 : Matrix J J ℂ) = UB * Matrix.diagonal (fun _ : J => (1 : ℂ)) * UB.conjTranspose := by
      simp [Matrix.diagonal_one, hUB2]
    rw [h1eq]
    dsimp [Y]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext j₁ j₂
    by_cases h : j₁ = j₂ <;> simp [h]
  have htrA : (Matrix.trace ((Matrix.of fun x y => ∑ j : J, A (x, j) (y, j)) * X)).re = cA := by
    rw [hρA_eq]
    dsimp [X]
    rw [trace_mul_unitary_diag]
    have h1 : ∀ i, ∑ i' : I, dA i * μ i' * ‖(UA.conjTranspose * UA) i i'‖ ^ 2 = dA i * μ i := by
      intro i
      rw [hUA1]
      trans ∑ i' : I, if i = i' then dA i * μ i' else 0
      · refine Finset.sum_congr rfl fun i' _ => ?_
        by_cases h : i = i' <;> simp [Matrix.one_apply, h]
      · simp
    simp_rw [h1]
    have h2 : ∀ i, dA i * μ i = dA i ^ K / cA ^ (K - 1) := by
      intro i
      dsimp [μ]
      rw [Real.div_rpow (hdA i) (le_of_lt hcA0), mul_div_assoc']
      congr 1
      by_cases hi : dA i = 0
      · simp [hi, Real.zero_rpow (ne_of_gt hK0)]
      · have hipos : 0 < dA i := lt_of_le_of_ne (hdA i) (Ne.symm hi)
        rw [← Real.rpow_one_add' (le_of_lt hipos) (by linarith)]
        ring_nf
    simp_rw [h2, ← Finset.sum_div, ← hcAK]
    rw [← Real.rpow_sub hcA0]
    ring_nf
    exact Real.rpow_one cA
  have htrB : (Matrix.trace ((Matrix.of fun u v => ∑ i : I, A (i, u) (i, v)) * Y)).re = cB := by
    rw [hρB_eq]
    dsimp [Y]
    rw [trace_mul_unitary_diag]
    have h1 : ∀ j, ∑ j' : J, dB j * ν j' * ‖(UB.conjTranspose * UB) j j'‖ ^ 2 = dB j * ν j := by
      intro j
      rw [hUB1]
      trans ∑ j' : J, if j = j' then dB j * ν j' else 0
      · refine Finset.sum_congr rfl fun j' _ => ?_
        by_cases h : j = j' <;> simp [Matrix.one_apply, h]
      · simp
    simp_rw [h1]
    have h2 : ∀ j, dB j * ν j = dB j ^ K / cB ^ (K - 1) := by
      intro j
      dsimp [ν]
      rw [Real.div_rpow (hdB j) (le_of_lt hcB0), mul_div_assoc']
      congr 1
      by_cases hj : dB j = 0
      · simp [hj, Real.zero_rpow (ne_of_gt hK0)]
      · have hjpos : 0 < dB j := lt_of_le_of_ne (hdB j) (Ne.symm hj)
        rw [← Real.rpow_one_add' (le_of_lt hjpos) (by linarith)]
        ring_nf
    simp_rw [h2, ← Finset.sum_div, ← hcBK]
    rw [← Real.rpow_sub hcB0]
    ring_nf
    exact Real.rpow_one cB
  have htr1 : (Matrix.trace A).re = 1 := by
    rw [hA_eq, Matrix.trace_mul_cycle, hUAB1, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    simp_rw [Complex.ofReal_re]
    exact hsum_a
  have hnonneg : 0 ≤ (Matrix.trace (A * Matrix.kroneckerMap (· * ·) (1 - X) (1 - Y))).re := by
    rw [hA_eq, h1X, h1Y, kronecker_unitary_diag, trace_mul_unitary_diag]
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun ij _ => ?_
    exact mul_nonneg (mul_nonneg (ha k) (mul_nonneg (sub_nonneg.2 (hμ1 ij.1)) (sub_nonneg.2 (hν1 ij.2))))
      (sq_nonneg _)
  have hholder : (Matrix.trace (A * Matrix.kroneckerMap (· * ·) X Y)).re ≤ cAB := by
    rw [hA_eq]
    dsimp [X, Y]
    rw [kronecker_unitary_diag]
    have hbp : ∑ ij : I × J, (μ ij.1 * ν ij.2) ^ p = 1 := by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ i j, (μ i * ν j) ^ p = μ i ^ p * ν j ^ p :=
        fun i j => Real.mul_rpow (hμ0 i) (hν0 j)
      simp_rw [hterm, ← Finset.mul_sum, hνp, mul_one]
      exact hμp
    exact holder_unitary_diag UAB (Matrix.kroneckerMap (· * ·) UA UB) hUAB1 hUAB2
      (kronecker_unitary_left UA UB hUA1 hUB1) (kronecker_unitary_right UA UB hUA2 hUB2)
      a (fun ij => μ ij.1 * ν ij.2) ha (fun ij => mul_nonneg (hμ0 ij.1) (hν0 ij.2))
      hK hA_b.1 hbp
  have hlin : (Matrix.trace (A * Matrix.kroneckerMap (· * ·) X (1 : Matrix J J ℂ))).re +
      (Matrix.trace (A * Matrix.kroneckerMap (· * ·) (1 : Matrix I I ℂ) Y)).re -
      (Matrix.trace (A * Matrix.kroneckerMap (· * ·) (1 : Matrix I I ℂ) (1 : Matrix J J ℂ))).re =
      (Matrix.trace (A * Matrix.kroneckerMap (· * ·) X Y)).re -
      (Matrix.trace (A * Matrix.kroneckerMap (· * ·) (1 - X) (1 - Y))).re := by
    have hmat := congrArg (fun M => (Matrix.trace (A * M)).re) (kronecker_identity X Y)
    simpa only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re] using hmat
  rw [trace_mul_kron_one_right, trace_mul_kron_one_left, trace_mul_kron_one_one,
    htrA, htrB, htr1] at hlin
  linarith

private lemma powerset_union_sum {α : Type*} [DecidableEq α] {s t : Finset α}
    (hdisj : Disjoint s t) (f : Finset α → ℝ) :
    ∑ γ ∈ (s ∪ t).powerset, f γ =
    ∑ a ∈ s.powerset, ∑ b ∈ t.powerset, f (a ∪ b) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.1 hp with ⟨ha, hb⟩
    rw [Finset.mem_powerset] at ha hb ⊢
    exact Finset.union_subset_union ha hb
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.1 hp₁ with ⟨ha₁, hb₁⟩
    rcases Finset.mem_product.1 hp₂ with ⟨ha₂, hb₂⟩
    rw [Finset.mem_powerset] at ha₁ hb₁ ha₂ hb₂
    have hdisj1 : Disjoint p₁.1 t := Disjoint.mono_left ha₁ hdisj
    have hdisj2 : Disjoint p₂.1 t := Disjoint.mono_left ha₂ hdisj
    have hdisj3 : Disjoint s p₁.2 := Disjoint.mono_right hb₁ hdisj
    have hdisj4 : Disjoint s p₂.2 := Disjoint.mono_right hb₂ hdisj
    have h1 : p₁.1 = p₂.1 := by
      have : (p₁.1 ∪ p₁.2) ∩ s = (p₂.1 ∪ p₂.2) ∩ s := congrArg (· ∩ s) heq
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        Finset.inter_eq_left.2 ha₁, Finset.inter_eq_left.2 ha₂,
        (Finset.disjoint_iff_inter_eq_empty.1 hdisj3.symm),
        (Finset.disjoint_iff_inter_eq_empty.1 hdisj4.symm),
        Finset.union_empty, Finset.union_empty] at this
      exact this
    have h2 : p₁.2 = p₂.2 := by
      have : (p₁.1 ∪ p₁.2) ∩ t = (p₂.1 ∪ p₂.2) ∩ t := congrArg (· ∩ t) heq
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        Finset.inter_eq_left.2 hb₁, Finset.inter_eq_left.2 hb₂,
        (Finset.disjoint_iff_inter_eq_empty.1 hdisj1),
        (Finset.disjoint_iff_inter_eq_empty.1 hdisj2),
        Finset.empty_union, Finset.empty_union] at this
      exact this
    exact Prod.ext h1 h2
  · intro γ hγ
    rw [Finset.mem_coe, Finset.mem_powerset] at hγ
    refine ⟨(γ ∩ s, γ ∩ t), ?_, ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_powerset.2 Finset.inter_subset_right,
        Finset.mem_powerset.2 Finset.inter_subset_right⟩)
    · dsimp only
      rw [← Finset.inter_union_distrib_left]
      exact Finset.inter_eq_left.2 hγ
  · intro _ _; rfl

private lemma redDensity_marg_trace {n : ℕ} (ψ : (Fin n → Fin 2) → ℂ)
    (α β : Finset (Fin n)) (hdisj : Disjoint α β) :
    let e : (↥(α ∪ β) → Fin 2) ≃ (↥α → Fin 2) × (↥β → Fin 2) :=
      { toFun := fun w => (fun i => w ⟨i.1, Finset.mem_union_left β i.2⟩,
          fun j => w ⟨j.1, Finset.mem_union_right α j.2⟩)
        invFun := fun p i =>
          if hi : i.1 ∈ α then p.1 ⟨i.1, hi⟩
          else p.2 ⟨i.1, (Finset.mem_union.1 i.2).resolve_left hi⟩
        left_inv := fun w => by
          funext ⟨i, hi⟩
          by_cases h : i ∈ α <;> simp [h]
        right_inv := fun ⟨x, y⟩ => by
          ext ⟨i, hi⟩
          · simp [hi]
          · have hni : i ∉ α := Finset.disjoint_right.1 hdisj hi
            simp [hni] }
    let join (γ : Finset (Fin n)) (x : ↥γ → Fin 2) (z : {i : Fin n // i ∉ γ} → Fin 2) :
        Fin n → Fin 2 :=
      (Equiv.piEquivPiSubtypeProd (· ∈ γ) (fun _ => Fin 2)).symm (x, z)
    let ρ (γ : Finset (Fin n)) : Matrix (↥γ → Fin 2) (↥γ → Fin 2) ℂ :=
      fun x y => ∑ z : ({i : Fin n // i ∉ γ} → Fin 2),
        ψ (join γ x z) * star (ψ (join γ y z))
    let A : Matrix ((↥α → Fin 2) × (↥β → Fin 2)) ((↥α → Fin 2) × (↥β → Fin 2)) ℂ :=
      (ρ (α ∪ β)).submatrix e.symm e.symm
    (∀ x y, ∑ j : (↥β → Fin 2), A (x, j) (y, j) = ρ α x y) ∧
    (∀ u v, ∑ i : (↥α → Fin 2), A (i, u) (i, v) = ρ β u v) := by
  intro e join ρ A
  constructor
  · intro x y
    change ∑ j : (↥β → Fin 2), ρ (α ∪ β) (e.symm (x, j)) (e.symm (y, j)) = ρ α x y
    dsimp only [ρ]
    let f : (↥β → Fin 2) × ({i : Fin n // i ∉ α ∪ β} → Fin 2) ≃ ({i : Fin n // i ∉ α} → Fin 2) :=
      { toFun := fun p i =>
          if hi : i.1 ∈ β then p.1 ⟨i.1, hi⟩
          else p.2 ⟨i.1, by simp [i.2, hi]⟩
        invFun := fun z =>
          (fun j => z ⟨j.1, Finset.disjoint_right.1 hdisj j.2⟩,
           fun k => z ⟨k.1, fun hk => k.2 (Finset.mem_union_left β hk)⟩)
        left_inv := fun ⟨j, z⟩ => by
          ext ⟨i, hi⟩
          · simp [hi]
          · have hni : i ∉ β := fun hb => hi (Finset.mem_union_right α hb)
            simp [hni]
        right_inv := fun z => by
          funext ⟨i, hi⟩
          by_cases h : i ∈ β <;> simp [h] }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv f _ _ fun ⟨j, z⟩ => ?_
    have hjoin : ∀ (x' : ↥α → Fin 2),
        join (α ∪ β) (e.symm (x', j)) z = join α x' (f (j, z)) := by
      intro x'
      funext i
      dsimp [join, e, f, Equiv.piEquivPiSubtypeProd]
      by_cases ha : i ∈ α
      · have hab : i ∈ α ∪ β := Finset.mem_union_left β ha
        simp [ha, hab]
      · by_cases hb : i ∈ β
        · have hab : i ∈ α ∪ β := Finset.mem_union_right α hb
          simp [ha, hb, hab]
        · have hab : i ∉ α ∪ β := by simp [ha, hb]
          simp [ha, hb, hab]
    rw [hjoin x, hjoin y]
  · intro u v
    change ∑ i : (↥α → Fin 2), ρ (α ∪ β) (e.symm (i, u)) (e.symm (i, v)) = ρ β u v
    dsimp only [ρ]
    let f : (↥α → Fin 2) × ({i : Fin n // i ∉ α ∪ β} → Fin 2) ≃ ({i : Fin n // i ∉ β} → Fin 2) :=
      { toFun := fun p i =>
          if hi : i.1 ∈ α then p.1 ⟨i.1, hi⟩
          else p.2 ⟨i.1, by simp [i.2, hi]⟩
        invFun := fun z =>
          (fun j => z ⟨j.1, Finset.disjoint_left.1 hdisj j.2⟩,
           fun k => z ⟨k.1, fun hk => k.2 (Finset.mem_union_right α hk)⟩)
        left_inv := fun ⟨j, z⟩ => by
          ext ⟨i, hi⟩
          · simp [hi]
          · have hni : i ∉ α := fun ha => hi (Finset.mem_union_left β ha)
            simp [hni]
        right_inv := fun z => by
          funext ⟨i, hi⟩
          by_cases h : i ∈ α <;> simp [h] }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv f _ _ fun ⟨i, z⟩ => ?_
    have hjoin : ∀ (u' : ↥β → Fin 2),
        join (α ∪ β) (e.symm (i, u')) z = join β u' (f (i, z)) := by
      intro u'
      funext k
      dsimp [join, e, f, Equiv.piEquivPiSubtypeProd]
      by_cases hb : k ∈ β
      · have hab : k ∈ α ∪ β := Finset.mem_union_right α hb
        have hna : k ∉ α := Finset.disjoint_right.1 hdisj hb
        simp [hb, hab, hna]
      · by_cases ha : k ∈ α
        · have hab : k ∈ α ∪ β := Finset.mem_union_left β ha
          simp [hb, ha, hab]
        · have hab : k ∉ α ∪ β := by simp [ha, hb]
          simp [hb, ha, hab]
    rw [hjoin u, hjoin v]

theorem wishpool_solution : wishpool_target_prop := by
  intro n ψ hψ K hK powerTrace gce s t hs ht hdisj
  have hK1 : 0 < K - 1 := by linarith
  have hpt : ∀ α ∈ s.powerset, ∀ β ∈ t.powerset,
      powerTrace α + powerTrace β ≤ 1 + powerTrace (α ∪ β) := by
    intro α hα β hβ
    by_cases hαe : α = ∅
    · subst hαe
      have h0 : powerTrace ∅ = 1 := by simp [powerTrace]
      rw [h0, Finset.empty_union]
    · by_cases hβe : β = ∅
      · subst hβe
        have h0 : powerTrace ∅ = 1 := by simp [powerTrace]
        rw [h0, Finset.union_empty, add_comm]
      · have hαβe : α ∪ β ≠ ∅ := by
          intro h
          exact hαe (Finset.union_eq_empty.1 h).1
        have hdisj' : Disjoint α β :=
          Disjoint.mono (Finset.mem_powerset.1 hα) (Finset.mem_powerset.1 hβ) hdisj
        let join (γ : Finset (Fin n)) (x : ↥γ → Fin 2) (z : {i : Fin n // i ∉ γ} → Fin 2) :
            Fin n → Fin 2 :=
          (Equiv.piEquivPiSubtypeProd (· ∈ γ) (fun _ => Fin 2)).symm (x, z)
        let ρ (γ : Finset (Fin n)) : Matrix (↥γ → Fin 2) (↥γ → Fin 2) ℂ :=
          fun x y => ∑ z : ({i : Fin n // i ∉ γ} → Fin 2),
            ψ (join γ x z) * star (ψ (join γ y z))
        have hpsd : ∀ γ : Finset (Fin n), (ρ γ).PosSemidef := by
          intro γ
          let M : Matrix ({i : Fin n // i ∉ γ} → Fin 2) (↥γ → Fin 2) ℂ :=
            fun z y => star (ψ (join γ y z))
          have hM : ρ γ = M.conjTranspose * M := by
            ext x y
            change ∑ z : ({i : Fin n // i ∉ γ} → Fin 2), ψ (join γ x z) * star (ψ (join γ y z)) =
              ∑ z : ({i : Fin n // i ∉ γ} → Fin 2), star (star (ψ (join γ x z))) * star (ψ (join γ y z))
            simp only [star_star]
          rw [hM]
          exact Matrix.posSemidef_conjTranspose_mul_self M
        have htr : ∀ γ : Finset (Fin n), (ρ γ).trace = 1 := by
          intro γ
          have h1 : (ρ γ).trace =
              ∑ x : (↥γ → Fin 2), ∑ z : ({i : Fin n // i ∉ γ} → Fin 2),
                ((‖ψ (join γ x z)‖ ^ 2 : ℝ) : ℂ) := by
            simp only [Matrix.trace, Matrix.diag, ρ]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [h1, ← Fintype.sum_prod_type']
          have h2 : (∑ p : (↥γ → Fin 2) × ({i : Fin n // i ∉ γ} → Fin 2),
              ((‖ψ (join γ p.1 p.2)‖ ^ 2 : ℝ) : ℂ)) =
              ∑ w : (Fin n → Fin 2), ((‖ψ w‖ ^ 2 : ℝ) : ℂ) :=
            Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ γ) (fun _ => Fin 2)).symm _ _
              (fun _ => rfl)
          rw [h2, ← Complex.ofReal_sum, hψ]
          simp
        have htrace_rpow : ∀ γ : Finset (Fin n), γ ≠ ∅ →
            powerTrace γ = ∑ i, ((hpsd γ).isHermitian.eigenvalues i) ^ K := by
          intro γ hγ
          dsimp [powerTrace]
          simp only [hγ, ↓reduceIte]
          have hH := (hpsd γ).isHermitian
          change (Matrix.trace ((ρ γ) ^ K)).re = _
          rw [CFC.rpow_eq_cfc_real (Matrix.nonneg_iff_posSemidef.2 (hpsd γ)), hH.cfc_eq]
          dsimp [Matrix.IsHermitian.cfc]
          rw [Matrix.trace_mul_cycle]
          have hstar : star (hH.eigenvectorUnitary : Matrix (↥γ → Fin 2) (↥γ → Fin 2) ℂ) *
              (hH.eigenvectorUnitary : Matrix (↥γ → Fin 2) (↥γ → Fin 2) ℂ) = 1 :=
            Unitary.coe_star_mul_self hH.eigenvectorUnitary
          rw [hstar, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp
        rw [htrace_rpow α hαe, htrace_rpow β hβe, htrace_rpow (α ∪ β) hαβe]
        let e : (↥(α ∪ β) → Fin 2) ≃ (↥α → Fin 2) × (↥β → Fin 2) :=
          { toFun := fun w => (fun i => w ⟨i.1, Finset.mem_union_left β i.2⟩,
              fun j => w ⟨j.1, Finset.mem_union_right α j.2⟩)
            invFun := fun p i =>
              if hi : i.1 ∈ α then p.1 ⟨i.1, hi⟩
              else p.2 ⟨i.1, (Finset.mem_union.1 i.2).resolve_left hi⟩
            left_inv := fun w => by
              funext ⟨i, hi⟩
              by_cases h : i ∈ α <;> simp [h]
            right_inv := fun ⟨x, y⟩ => by
              ext ⟨i, hi⟩
              · simp [hi]
              · have hni : i ∉ α := Finset.disjoint_right.1 hdisj' hi
                simp [hni] }
        let A : Matrix ((↥α → Fin 2) × (↥β → Fin 2)) ((↥α → Fin 2) × (↥β → Fin 2)) ℂ :=
          (ρ (α ∪ β)).submatrix e.symm e.symm
        have hpart := redDensity_marg_trace ψ α β hdisj'
        have hH_AB := (hpsd (α ∪ β)).isHermitian
        have hH_A := (hpsd α).isHermitian
        have hH_B := (hpsd β).isHermitian
        let U0 : Matrix (↥(α ∪ β) → Fin 2) (↥(α ∪ β) → Fin 2) ℂ := hH_AB.eigenvectorUnitary
        let UAB : Matrix ((↥α → Fin 2) × (↥β → Fin 2)) (↥(α ∪ β) → Fin 2) ℂ :=
          U0.submatrix e.symm id
        let UA : Matrix (↥α → Fin 2) (↥α → Fin 2) ℂ := hH_A.eigenvectorUnitary
        let UB : Matrix (↥β → Fin 2) (↥β → Fin 2) ℂ := hH_B.eigenvectorUnitary
        have hU01 : U0.conjTranspose * U0 = 1 := Unitary.coe_star_mul_self hH_AB.eigenvectorUnitary
        have hU02 : U0 * U0.conjTranspose = 1 := Unitary.coe_mul_star_self hH_AB.eigenvectorUnitary
        have hUA1 : UA.conjTranspose * UA = 1 := Unitary.coe_star_mul_self hH_A.eigenvectorUnitary
        have hUA2 : UA * UA.conjTranspose = 1 := Unitary.coe_mul_star_self hH_A.eigenvectorUnitary
        have hUB1 : UB.conjTranspose * UB = 1 := Unitary.coe_star_mul_self hH_B.eigenvectorUnitary
        have hUB2 : UB * UB.conjTranspose = 1 := Unitary.coe_mul_star_self hH_B.eigenvectorUnitary
        have hUAB1 : UAB.conjTranspose * UAB = 1 := by
          ext k₁ k₂
          have h1 : (U0.conjTranspose * U0) k₁ k₂ = (1 : Matrix _ _ ℂ) k₁ k₂ := by rw [hU01]
          rw [← h1]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, UAB, Matrix.submatrix_apply, id]
          exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
        have hUAB2 : UAB * UAB.conjTranspose = 1 := by
          ext p₁ p₂
          have h1 : (U0 * U0.conjTranspose) (e.symm p₁) (e.symm p₂) =
              (1 : Matrix _ _ ℂ) (e.symm p₁) (e.symm p₂) := by rw [hU02]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, UAB, Matrix.submatrix_apply, id,
            Matrix.one_apply] at h1 ⊢
          rw [h1]
          simp [e.symm.injective.eq_iff]
        have hA_eq : A = UAB * Matrix.diagonal (fun k => (hH_AB.eigenvalues k : ℂ)) *
            UAB.conjTranspose := by
          have hspec := hH_AB.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at hspec
          ext p₁ p₂
          have h1 := congrArg (fun M => M (e.symm p₁) (e.symm p₂)) hspec
          simpa [A, UAB, U0, Function.comp_def, Matrix.submatrix_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose] using h1
        have hρA_eq : (Matrix.of fun x y => ∑ j : (↥β → Fin 2), A (x, j) (y, j)) =
            UA * Matrix.diagonal (fun i => (hH_A.eigenvalues i : ℂ)) * UA.conjTranspose := by
          have hspec := hH_A.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at hspec
          ext x y
          simp only [Matrix.of_apply]
          rw [hpart.1 x y]
          have h1 := congrArg (fun M => M x y) hspec
          dsimp only [ρ] at h1
          simpa [UA, Function.comp_def, Matrix.star_eq_conjTranspose] using h1
        have hρB_eq : (Matrix.of fun u v => ∑ i : (↥α → Fin 2), A (i, u) (i, v)) =
            UB * Matrix.diagonal (fun j => (hH_B.eigenvalues j : ℂ)) * UB.conjTranspose := by
          have hspec := hH_B.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at hspec
          ext u v
          simp only [Matrix.of_apply]
          rw [hpart.2 u v]
          have h1 := congrArg (fun M => M u v) hspec
          dsimp only [ρ] at h1
          simpa [UB, Function.comp_def, Matrix.star_eq_conjTranspose] using h1
        have hsum_eig : ∀ γ : Finset (Fin n), ∑ i, (hpsd γ).isHermitian.eigenvalues i = 1 := by
          intro γ
          have h1 := (hpsd γ).isHermitian.trace_eq_sum_eigenvalues
          rw [htr γ] at h1
          have h2 := congrArg Complex.re h1
          simpa [Complex.re_sum] using h2.symm
        exact audenaert_ineq A UAB hUAB1 hUAB2
          hH_AB.eigenvalues (hpsd (α ∪ β)).eigenvalues_nonneg (hsum_eig (α ∪ β)) hA_eq
          UA hUA1 hUA2 hH_A.eigenvalues (hpsd α).eigenvalues_nonneg (hsum_eig α) hρA_eq
          UB hUB1 hUB2 hH_B.eigenvalues (hpsd β).eigenvalues_nonneg (hsum_eig β) hρB_eq hK
  have hsum_ineq :
      ∑ α ∈ s.powerset, ∑ β ∈ t.powerset, (powerTrace α + powerTrace β) ≤
      ∑ α ∈ s.powerset, ∑ β ∈ t.powerset, (1 + powerTrace (α ∪ β)) :=
    Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => hpt α hα β hβ
  have hlhs : ∑ α ∈ s.powerset, ∑ β ∈ t.powerset, (powerTrace α + powerTrace β) =
      (2 : ℝ) ^ t.card * (∑ α ∈ s.powerset, powerTrace α) +
      (2 : ℝ) ^ s.card * (∑ β ∈ t.powerset, powerTrace β) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.mul_sum]
  have hrhs : ∑ α ∈ s.powerset, ∑ β ∈ t.powerset, (1 + powerTrace (α ∪ β)) =
      (2 : ℝ) ^ (s.card + t.card) + ∑ γ ∈ (s ∪ t).powerset, powerTrace γ := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    rw [powerset_union_sum hdisj powerTrace]
  rw [hlhs, hrhs] at hsum_ineq
  dsimp [gce]
  rw [Finset.card_union_of_disjoint hdisj]
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s.card := by positivity
  have h2t : (0 : ℝ) < (2 : ℝ) ^ t.card := by positivity
  have h2st : (0 : ℝ) < (2 : ℝ) ^ (s.card + t.card) := by positivity
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hK1)
  have hdiv : ((2 : ℝ) ^ t.card * ∑ α ∈ s.powerset, powerTrace α +
      (2 : ℝ) ^ s.card * ∑ β ∈ t.powerset, powerTrace β) / (2 : ℝ) ^ (s.card + t.card) ≤
      ((2 : ℝ) ^ (s.card + t.card) + ∑ γ ∈ (s ∪ t).powerset, powerTrace γ) /
      (2 : ℝ) ^ (s.card + t.card) :=
    div_le_div_of_nonneg_right hsum_ineq (le_of_lt h2st)
  have hsimp1 : ((2 : ℝ) ^ t.card * ∑ α ∈ s.powerset, powerTrace α +
      (2 : ℝ) ^ s.card * ∑ β ∈ t.powerset, powerTrace β) / (2 : ℝ) ^ (s.card + t.card) =
      1 / (2 : ℝ) ^ s.card * ∑ α ∈ s.powerset, powerTrace α +
      1 / (2 : ℝ) ^ t.card * ∑ β ∈ t.powerset, powerTrace β := by
    rw [pow_add]
    field_simp [ne_of_gt h2s, ne_of_gt h2t]
  have hsimp2 : ((2 : ℝ) ^ (s.card + t.card) + ∑ γ ∈ (s ∪ t).powerset, powerTrace γ) /
      (2 : ℝ) ^ (s.card + t.card) =
      1 + 1 / (2 : ℝ) ^ (s.card + t.card) * ∑ γ ∈ (s ∪ t).powerset, powerTrace γ := by
    field_simp [ne_of_gt h2st]
  rw [hsimp1, hsimp2] at hdiv
  linarith
