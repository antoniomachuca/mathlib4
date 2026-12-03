/-
Copyright (c) 2026 Antonio Machuca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Machuca
-/
import Mathlib.NumberTheory.ModularForms.JacobiTheta.GaussSum
import Mathlib.LinearAlgebra.QuadraticForm.IntOrthSublattice
import Mathlib.LinearAlgebra.BilinearForm.Milgram
import Mathlib.LinearAlgebra.BilinearForm.VanDerBlij

/-!
# Tests and Controls for Quadratic Gauss Sum Sign, Milgram's Formula, and van der Blij's Theorem

Independent positive and negative controls exercising PR 1–4:
* 1-D Gauss sums at `m = 1` and `m = 2`, plus `gauss_sum_4m`.
* Root lattice `A₂ = !![2, 1; 1, 2]` (Milgram vs. explicit 3-element sum).
* Rank-3 even lattice `A₃ = !![2, -1, 0; -1, 2, -1; 0, -1, 2]` (Milgram vs. explicit 4-element sum).
* `n = 0` edge cases for Milgram and even unimodular rank.
* Negative control: no rank-2 even positive-definite unimodular lattice exists.
* Overlattice invariance with `det P = -2 < 0` on `A₂` and on indefinite hyperbolic plane `U`.
* van der Blij's theorem on `I_n` with `w = (1, …, 1)` and on non-diagonal odd unimodular
  `!![1, 1; 1, 2]` with non-minimal characteristic vector `![2, 3]`.
-/

namespace MathlibTestMilgram

open Complex Real Finset Matrix
open scoped Real

/-! ### PR 1 controls: 1-D quadratic Gauss sum -/

theorem test_gauss_sum_m1 :
    Complex.exp (π * I * (0 : ℂ) ^ 2 / (2 * (1 : ℂ))) +
      Complex.exp (π * I * (1 : ℂ) ^ 2 / (2 * (1 : ℂ))) = 1 + I := by
  have h := gauss_sum_even_rank1 (m := 1) one_pos
  simp only [Nat.cast_one, Real.sqrt_one, ofReal_one, one_mul] at h
  simpa [Finset.sum_range_succ] using h

theorem test_gauss_sum_m2 :
    (1 : ℂ) + Complex.exp (π * I / 4) + (-1) + Complex.exp (π * I / 4) =
      (Real.sqrt 2 : ℂ) * (1 + I) := by
  have h := gauss_sum_even_rank1 (m := 2) (by norm_num)
  have hexp : Complex.exp (π * I * (0 : ℂ) ^ 2 / (2 * (2 : ℂ))) +
      Complex.exp (π * I * (1 : ℂ) ^ 2 / (2 * (2 : ℂ))) +
      Complex.exp (π * I * (2 : ℂ) ^ 2 / (2 * (2 : ℂ))) +
      Complex.exp (π * I * (3 : ℂ) ^ 2 / (2 * (2 : ℂ))) = (Real.sqrt 2 : ℂ) * (1 + I) := by
    simpa [Finset.sum_range_succ, add_assoc] using h
  have h0 : Complex.exp (π * I * (0 : ℂ) ^ 2 / (2 * (2 : ℂ))) = 1 := by simp
  have h1 : Complex.exp (π * I * (1 : ℂ) ^ 2 / (2 * (2 : ℂ))) = Complex.exp (π * I / 4) := by
    congr 1; ring
  have h2 : Complex.exp (π * I * (2 : ℂ) ^ 2 / (2 * (2 : ℂ))) = -1 := by
    rw [show π * I * (2 : ℂ) ^ 2 / (2 * (2 : ℂ)) = π * I by ring, Complex.exp_pi_mul_I]
  have h3 : Complex.exp (π * I * (3 : ℂ) ^ 2 / (2 * (2 : ℂ))) = Complex.exp (π * I / 4) := by
    rw [show π * I * (3 : ℂ) ^ 2 / (2 * (2 : ℂ)) = π * I / 4 + 2 * π * I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rwa [h0, h1, h2, h3] at hexp

theorem test_gauss_sum_4m_m1 :
    ∑ r ∈ Finset.range (4 * 1), Complex.exp (2 * π * I * (r : ℂ) ^ 2 / (4 * (1 : ℂ))) =
      2 * (1 + I) := by
  have h := gauss_sum_4m (m := 1) one_pos
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  simpa [h4] using h

/-! ### Non-shadowing check for `_root_.Matrix.PosDef` -/

example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hpd : _root_.Matrix.PosDef (A.map (Int.cast : ℤ → ℝ)))
    (heven : ∀ i, Even (A i i)) :
    ∑ᶠ x : DiscriminantGroup A, discChar A x =
      (Real.sqrt (A.det : ℝ) : ℂ) * Complex.exp ((n : ℂ) * Real.pi * Complex.I / 4) :=
  Matrix.milgram_even_posDef A hpd heven

/-! ### Edge cases `n = 0` and rank-2 negative control -/

theorem test_n0_milgram :
    let A : Matrix (Fin 0) (Fin 0) ℤ := Matrix.of fun i _ ↦ Fin.elim0 i
    ∑ᶠ x : DiscriminantGroup A, discChar A x = 1 := by
  intro A
  have hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext i; exact Fin.elim0 i
    · intro x hx; exfalso; apply hx; ext i; exact Fin.elim0 i
  simpa [A] using milgram_even_posDef A hpd (fun i ↦ Fin.elim0 i)

theorem test_n0_even_unimodular : 8 ∣ (0 : ℕ) := by
  let A : Matrix (Fin 0) (Fin 0) ℤ := Matrix.of fun i _ ↦ Fin.elim0 i
  have hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext i; exact Fin.elim0 i
    · intro x hx; exfalso; apply hx; ext i; exact Fin.elim0 i
  exact even_unimodular_rank_dvd_eight_of_posDef A hpd (fun i ↦ Fin.elim0 i) (by simp [A])

theorem test_no_rank2_even_unimodular :
    ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
        (A.map (Int.cast : ℤ → ℝ)).PosDef ∧ (∀ i, Even (A i i)) ∧ A.det = 1 := by
  rintro ⟨A, hpd, heven, hdet⟩
  have h8 := even_unimodular_rank_dvd_eight_of_posDef A hpd heven hdet
  omega

/-! ### Root lattice `A₂ = !![2, 1; 1, 2]` controls -/

def matA2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 2]

lemma matA2_isSymm : matA2.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma matA2_even : ∀ i : Fin 2, Even (matA2 i i) := fun i ↦ by fin_cases i <;> exact ⟨1, rfl⟩
lemma matA2_det : matA2.det = 3 := by simp [matA2, Matrix.det_fin_two]

lemma matA2_posDef : (matA2.map (Int.cast : ℤ → ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [matA2]
  · intro x hx
    have hval : star x ⬝ᵥ (matA2.map (Int.cast : ℤ → ℝ)).mulVec x =
        (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp only [matA2, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num; ring
    rw [hval]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext i; fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

theorem test_A2_milgram :
    ∑ᶠ x : DiscriminantGroup matA2, discChar matA2 x = (Real.sqrt 3 : ℂ) * Complex.I := by
  have hm := milgram_even_posDef matA2 matA2_posDef matA2_even
  rw [matA2_det] at hm
  rw [hm]
  have hsq : Real.sqrt ((3 : ℤ) : ℝ) = Real.sqrt 3 := by norm_num
  have hexp : Complex.exp (((2 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I / 4) = Complex.I := by
    rw [show ((2 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I / 4 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [hsq, hexp]

theorem test_A2_explicit :
    ∑ᶠ x : DiscriminantGroup matA2, discChar matA2 x =
      discChar matA2 (Submodule.Quotient.mk ![0, 0]) +
        discChar matA2 (Submodule.Quotient.mk ![1, 0]) +
        discChar matA2 (Submodule.Quotient.mk ![2, 0]) ∧
    discChar matA2 (Submodule.Quotient.mk ![0, 0]) +
      discChar matA2 (Submodule.Quotient.mk ![1, 0]) +
      discChar matA2 (Submodule.Quotient.mk ![2, 0]) =
      (Real.sqrt 3 : ℂ) * Complex.I := by
  classical
  have hdet_ne : matA2.det ≠ 0 := by rw [matA2_det]; norm_num
  let _ : Fintype (DiscriminantGroup matA2) :=
    @Fintype.ofFinite _ (finite_discriminantGroup matA2 hdet_ne)
  rw [finsum_eq_sum_of_fintype]
  have hne_mod3 : ∀ a b : ℤ,
      Submodule.Quotient.mk (p := discSubmodule matA2) ![a, 0] =
        Submodule.Quotient.mk (p := discSubmodule matA2) ![b, 0] → (3 : ℤ) ∣ a - b := by
    intro a b hab
    obtain ⟨u, hu⟩ := (Submodule.Quotient.eq (discSubmodule matA2)).mp hab
    have h0 : 2 * u 0 + u 1 = a - b := by
      simpa [matA2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hu 0
    have h1 : u 0 + 2 * u 1 = 0 := by
      simpa [matA2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hu 1
    exact ⟨-u 1, by linarith⟩
  let q0 : DiscriminantGroup matA2 := Submodule.Quotient.mk ![0, 0]
  let q1 : DiscriminantGroup matA2 := Submodule.Quotient.mk ![1, 0]
  let q2 : DiscriminantGroup matA2 := Submodule.Quotient.mk ![2, 0]
  have h01 : q0 ≠ q1 := fun h ↦ by have := hne_mod3 0 1 h; omega
  have h02 : q0 ≠ q2 := fun h ↦ by have := hne_mod3 0 2 h; omega
  have h12 : q1 ≠ q2 := fun h ↦ by have := hne_mod3 1 2 h; omega
  let S3 : Finset (DiscriminantGroup matA2) := {q0, q1, q2}
  have hcard3 : Fintype.card (DiscriminantGroup matA2) = 3 := by
    rw [card_discriminantGroup matA2 hdet_ne, matA2_det]; rfl
  have hS3_univ : S3 = Finset.univ :=
    Finset.eq_univ_of_card S3 (by simp [S3, h01, h02, h12, hcard3])
  have hsum_eq : ∑ x : DiscriminantGroup matA2, discChar matA2 x =
      discChar matA2 q0 + discChar matA2 q1 + discChar matA2 q2 := by
    rw [← hS3_univ]
    simp only [S3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12,
      or_self, not_false_eq_true, Finset.sum_singleton]
    ring
  refine ⟨hsum_eq, ?_⟩
  have hadj : matA2.adjugate = !![2, -1; -1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matA2, Matrix.adjugate_fin_two]
  have h0 : discChar matA2 q0 = 1 := by
    rw [discChar_mk matA2_isSymm matA2_even hdet_ne]; simp [discQuadVal]
  have h1 : discChar matA2 q1 = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) := by
    rw [discChar_mk matA2_isSymm matA2_even hdet_ne]; unfold discQuadVal
    rw [hadj, matA2_det]; congr 1
    have hdot : (![1, 0] : Fin 2 → ℤ) ⬝ᵥ
        (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![1, 0] = 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hdot]; push_cast; ring
  have h2 : discChar matA2 q2 = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) := by
    rw [discChar_mk matA2_isSymm matA2_even hdet_ne]; unfold discQuadVal
    rw [hadj, matA2_det]
    have hdot : (![2, 0] : Fin 2 → ℤ) ⬝ᵥ
        (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![2, 0] = 8 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hdot, show (Real.pi : ℂ) * Complex.I * ((8 : ℤ) : ℂ) / ((3 : ℤ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I / 3 + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [h0, h1, h2]
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) =
      -(1 / 2 : ℂ) + ((Real.sqrt 3 : ℂ) / 2) * Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [hcos, hsin]; push_cast; ring
  rw [hexp]; ring

/-! ### Overlattice controls with `det P = -2 < 0` and indefinite hyperbolic plane `U` -/

theorem test_overlattice_neg_detP :
    let P : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℤ := Pᵀ * matA2 * P
    P.det = -2 ∧
    ∑ᶠ x : DiscriminantGroup B, discChar B x = (2 : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I) := by
  intro P B
  have hP : P.det = -2 := by simp [P, Matrix.det_fin_two]
  have hA : matA2.det ≠ 0 := by rw [matA2_det]; norm_num
  have hPne : P.det ≠ 0 := by rw [hP]; norm_num
  refine ⟨hP, ?_⟩
  rw [overlattice_gauss_sum matA2 P matA2_isSymm matA2_even hA hPne, test_A2_milgram, hP]
  norm_num

theorem test_overlattice_indefinite :
    let U : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
    let P : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℤ := Pᵀ * U * P
    U.det = -1 ∧ P.det = -2 ∧ ∑ᶠ x : DiscriminantGroup B, discChar B x = 2 := by
  intro U P B
  have hUdet : U.det = -1 := by simp [U, Matrix.det_fin_two]
  have hPdet : P.det = -2 := by simp [P, Matrix.det_fin_two]
  have hUne : U.det ≠ 0 := by rw [hUdet]; norm_num
  have hPne : P.det ≠ 0 := by rw [hPdet]; norm_num
  have hUsym : U.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hUeven : ∀ i : Fin 2, Even (U i i) := fun i ↦ by fin_cases i <;> exact ⟨0, rfl⟩
  refine ⟨hUdet, hPdet, ?_⟩
  let _ : Fintype (DiscriminantGroup U) :=
    @Fintype.ofFinite _ (finite_discriminantGroup U hUne)
  have hcard1 : Fintype.card (DiscriminantGroup U) = 1 := by
    rw [card_discriminantGroup U hUne, hUdet]; rfl
  have _ : Subsingleton (DiscriminantGroup U) := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
  have hsumU : ∑ᶠ y : DiscriminantGroup U, discChar U y = 1 := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_subsingleton _ 0, discChar_zero hUsym hUeven hUne]
  rw [overlattice_gauss_sum U P hUsym hUeven hUne hPne, hsumU, hPdet]
  norm_num

/-! ### van der Blij controls: `I_n` and non-diagonal odd unimodular `!![1, 1; 1, 2]` -/

theorem test_van_der_blij_identity (n : ℕ) :
    (((fun _ : Fin n ↦ (1 : ℤ)) ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℤ).mulVec (fun _ ↦ 1) : ℤ) :
        ZMod 8) = (n : ZMod 8) := by
  have hpd : ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)).PosDef := by
    have hmap : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [hmap]; exact Matrix.PosDef.one
  refine van_der_blij_of_posDef (1 : Matrix (Fin n) (Fin n) ℤ) hpd Matrix.det_one (fun _ ↦ 1) ?_
  intro x
  simp only [Matrix.one_mulVec, dotProduct, one_mul, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hidem : ∀ t : ZMod 2, t * t = t := by decide
  exact hidem (x i : ZMod 2)

theorem test_van_der_blij_nondiag_odd :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 2]
    let w : Fin 2 → ℤ := ![2, 3]
    ((w ⬝ᵥ A.mulVec w : ℤ) : ZMod 8) = (2 : ZMod 8) := by
  intro A w
  have hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    · intro x hx
      have hval : star x ⬝ᵥ (A.map (Int.cast : ℤ → ℝ)).mulVec x =
          (x 0 + x 1) ^ 2 + (x 1) ^ 2 := by
        simp only [A, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num; ring
      rw [hval]
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h; push Not at h; apply hx; ext i; fin_cases i
        · exact h.1
        · exact h.2
      rcases hne with h0 | h1
      · by_cases hx1 : x 1 = 0
        · rw [hx1]; nlinarith [sq_pos_of_ne_zero h0]
        · nlinarith [sq_nonneg (x 0 + x 1), sq_pos_of_ne_zero hx1]
      · nlinarith [sq_nonneg (x 0 + x 1), sq_pos_of_ne_zero h1]
  have hdet : A.det = 1 := by simp [A, Matrix.det_fin_two]
  refine van_der_blij_of_posDef A hpd hdet w ?_
  intro x
  have hL : x ⬝ᵥ A.mulVec x = x 0 * x 0 + 2 * x 0 * x 1 + 2 * x 1 * x 1 := by
    simp only [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hR : w ⬝ᵥ A.mulVec x = 5 * x 0 + 8 * x 1 := by
    simp only [A, w, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hL, hR]; push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h5 : (5 : ZMod 2) = 1 := rfl
  have h8 : (8 : ZMod 2) = 0 := rfl
  have hidem : ∀ t : ZMod 2, t * t = t := by decide
  rw [h2, h5, h8, hidem (x 0 : ZMod 2)]
  ring

/-! ### Rank-3 even lattice `A₃` control -/

def matA3 : Matrix (Fin 3) (Fin 3) ℤ := !![2, -1, 0; -1, 2, -1; 0, -1, 2]

theorem test_A3_milgram_and_explicit :
    ∑ᶠ x : DiscriminantGroup matA3, discChar matA3 x =
      2 * Complex.exp (3 * (Real.pi : ℂ) * Complex.I / 4) ∧
    (discChar matA3 (Submodule.Quotient.mk ![0, 0, 0]) +
     discChar matA3 (Submodule.Quotient.mk ![1, 0, 0]) +
     discChar matA3 (Submodule.Quotient.mk ![2, 0, 0]) +
     discChar matA3 (Submodule.Quotient.mk ![3, 0, 0])) =
      2 * Complex.exp (3 * (Real.pi : ℂ) * Complex.I / 4) := by
  have hdet : matA3.det = 4 := by simp [matA3, Matrix.det_fin_three]
  have hdet_ne : matA3.det ≠ 0 := by rw [hdet]; norm_num
  have hsym : matA3.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have heven : ∀ i : Fin 3, Even (matA3 i i) := fun i ↦ by fin_cases i <;> exact ⟨1, rfl⟩
  have hpd : (matA3.map (Int.cast : ℤ → ℝ)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [matA3]
    · intro x hx
      have hval : star x ⬝ᵥ (matA3.map (Int.cast : ℤ → ℝ)).mulVec x =
          (x 0) ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2) ^ 2 := by
        simp [matA3, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
      rw [hval]
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra h; push Not at h; apply hx; ext i; fin_cases i
        · exact h.1
        · exact h.2.1
        · exact h.2.2
      rcases hne with h0 | h1 | h2
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2),
          sq_nonneg (x 2)]
      · by_cases h0' : x 0 = 0
        · rw [h0']; nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]
        · nlinarith [sq_pos_of_ne_zero h0', sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2),
            sq_nonneg (x 2)]
      · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (x 0), sq_nonneg (x 0 - x 1),
          sq_nonneg (x 1 - x 2)]
  constructor
  · have hm := milgram_even_posDef matA3 hpd heven
    rw [hdet] at hm
    have hsq : Real.sqrt ((4 : ℤ) : ℝ) = 2 := by
      rw [show ((4 : ℤ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [hm, hsq]; push_cast; ring
  · have hadj00 : (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ matA3.adjugate.mulVec ![1, 0, 0] = 3 := by
      have hadj : matA3.adjugate 0 0 = 3 := by simp [matA3, Matrix.adjugate_fin_three]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hadj]
    have hdot_scale : ∀ c : ℤ,
        (![c, 0, 0] : Fin 3 → ℤ) ⬝ᵥ matA3.adjugate.mulVec ![c, 0, 0] = 3 * c ^ 2 := fun c ↦ by
      have hvec : (![c, 0, 0] : Fin 3 → ℤ) = c • ![1, 0, 0] := by ext i; fin_cases i <;> simp
      rw [hvec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hadj00]; ring
    rw [discChar_mk hsym heven hdet_ne, discChar_mk hsym heven hdet_ne,
        discChar_mk hsym heven hdet_ne, discChar_mk hsym heven hdet_ne]
    unfold discQuadVal
    rw [hdot_scale 0, hdot_scale 1, hdot_scale 2, hdot_scale 3, hdet]
    have h0 : Complex.exp ((Real.pi : ℂ) * Complex.I * ((3 * 0 ^ 2 : ℤ) : ℂ) / ((4 : ℤ) : ℂ)) =
        1 := by simp
    have h1 : Complex.exp ((Real.pi : ℂ) * Complex.I * ((3 * 1 ^ 2 : ℤ) : ℂ) / ((4 : ℤ) : ℂ)) =
        Complex.exp (3 * (Real.pi : ℂ) * Complex.I / 4) := by congr 1; push_cast; ring
    have h2 : Complex.exp ((Real.pi : ℂ) * Complex.I * ((3 * 2 ^ 2 : ℤ) : ℂ) / ((4 : ℤ) : ℂ)) =
        -1 := by
      rw [show (Real.pi : ℂ) * Complex.I * ((3 * 2 ^ 2 : ℤ) : ℂ) / ((4 : ℤ) : ℂ) =
          (Real.pi : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I, mul_one]
    have h3 : Complex.exp ((Real.pi : ℂ) * Complex.I * ((3 * 3 ^ 2 : ℤ) : ℂ) / ((4 : ℤ) : ℂ)) =
        Complex.exp (3 * (Real.pi : ℂ) * Complex.I / 4) := by
      rw [show (Real.pi : ℂ) * Complex.I * ((3 * 3 ^ 2 : ℤ) : ℂ) / ((4 : ℤ) : ℂ) =
          3 * (Real.pi : ℂ) * Complex.I / 4 + ((3 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h0, h1, h2, h3]; ring

end MathlibTestMilgram
