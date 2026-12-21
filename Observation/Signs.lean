module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Signed lower construction

Unnormalized exponential moments for independent signs, a finite uniform bound over
all masks, and application to r-fold products of distinct primes. This is the finite
large-family estimate in the lower bound proof. No independence or concentration
hypotheses are imposed on the coefficient vectors.
-/

namespace Observation.Signs

open Finset Real
open scoped Classical

noncomputable section

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- A linear form evaluated on a Boolean sign assignment. -/
def linear (a : ι → ℝ) (ε : ι → Bool) : ℝ :=
  ∑ i, if ε i then a i else -a i

/-- Unnormalized moment estimate, obtained by factoring the finite sum. -/
theorem exp_moment (a : ι → ℝ) (t W : ℝ) (ha : ∀ i, |a i| ≤ W) :
    (∑ ε : ι → Bool, exp (t * linear a ε)) ≤
      (2 : ℝ) ^ Fintype.card ι * exp (t ^ 2 * (Fintype.card ι * W ^ 2) / 2) := by
  classical
  let f := fun (i : ι) (b : Bool) => exp (t * (if b then a i else -a i))
  calc
    _ = ∏ i, ∑ b, f i b := by
      rw [Fintype.prod_sum]
      simp only [linear, Finset.mul_sum, Real.exp_sum, f]
    _ ≤ ∏ _ : ι, 2 * exp ((t * W)^2 / 2) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
      · intro i _
        have hle : (t * a i) ^ 2 ≤ (t * W)^2 := by
          rw [mul_pow, mul_pow]
          exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((ha i).trans (le_abs_self W)))
            (sq_nonneg _)
        have hc := (Real.cosh_le_exp_half_sq (t * a i)).trans
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hle (by norm_num)))
        rw [Real.cosh_eq] at hc
        simp [f, Fintype.sum_bool, mul_neg]
        linarith
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, mul_pow, ← Real.exp_natCast_mul]
      congr 2
      ring

/-- A positive two-sided envelope of every bad mask. -/
def envelope (a : J → ι → ℝ) (t : ℝ) (ε : ι → Bool) : ℝ :=
  ∑ j, (exp (t * linear (a j) ε) + exp (-t * linear (a j) ε))

theorem envelope_nonneg (a : J → ι → ℝ) (t : ℝ) (ε : ι → Bool) :
    0 ≤ envelope a t ε := by
  apply Finset.sum_nonneg
  intro _ _
  positivity

theorem envelope_lower (a : J → ι → ℝ) (t D : ℝ) (ht : 0 ≤ t) (ε : ι → Bool)
    (h : ∃ j, D < |linear (a j) ε|) : exp (t * D) ≤ envelope a t ε := by
  obtain ⟨j,hj⟩ := h
  unfold envelope
  refine le_trans ?_ (Finset.single_le_sum (f := fun k =>
      exp (t * linear (a k) ε) + exp (-t * linear (a k) ε))
      (fun k _ => by positivity) (Finset.mem_univ j))
  rcases lt_abs.mp hj with hp | hn
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hp.le ht)) (Real.exp_pos _).le
  · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) ht

theorem envelope_upper (a : J → ι → ℝ) (t W : ℝ) (ha : ∀ j i, |a j i| ≤ W) :
    (∑ ε, envelope a t ε) ≤
      Fintype.card J * (2 * (2 : ℝ)^Fintype.card ι *
        exp (t^2 * (Fintype.card ι * W^2) / 2)) := by
  unfold envelope
  rw [Finset.sum_comm]
  apply le_trans (b := ∑ _ : J, 2 * (2 : ℝ)^Fintype.card ι *
      exp (t^2 * (Fintype.card ι * W^2) / 2))
  · apply Finset.sum_le_sum
    intro j _
    rw [Finset.sum_add_distrib]
    have hp := exp_moment (a j) t W (ha j)
    have hn := exp_moment (a j) (-t) W (ha j)
    rw [neg_sq] at hn
    exact (add_le_add hp hn).trans_eq (by ring)
  · simp [nsmul_eq_mul]

/-- At least half the assignments work simultaneously on every mask. -/
theorem many_signs (a : J → ι → ℝ) (D W : ℝ)
    (ha : ∀ j i, |a j i| ≤ W) (hD : 0 ≤ D)
    (hV : 0 < (Fintype.card ι : ℝ) * W^2)
    (hmargin : 4 * (Fintype.card J : ℝ) ≤
      exp (D^2 / (2 * (Fintype.card ι * W^2)))) :
    ∃ G : Finset (ι → Bool), 2^Fintype.card ι ≤ 2 * G.card ∧
      ∀ ε ∈ G, ∀ j, |linear (a j) ε| ≤ D := by
  classical
  let V : ℝ := Fintype.card ι * W^2
  let t := D / V
  let G := Finset.univ.filter (fun ε => ∀ j, |linear (a j) ε| ≤ D)
  let B := Finset.univ \ G
  have ht : 0 ≤ t := div_nonneg hD hV.le
  have htail : (B.card : ℝ) * exp (t * D) ≤
      Fintype.card J * (2 * (2 : ℝ)^Fintype.card ι * exp (t^2 * V / 2)) := by
    calc
      _ = ∑ _ ∈ B, exp (t * D) := by simp [nsmul_eq_mul]
      _ ≤ ∑ ε ∈ B, envelope a t ε := by
        apply Finset.sum_le_sum
        intro ε hε
        apply envelope_lower a t D ht
        by_contra! hbad
        exact (Finset.mem_sdiff.mp hε).2 (Finset.mem_filter.mpr ⟨mem_univ _, hbad⟩)
      _ ≤ ∑ ε, envelope a t ε :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun ε _ _ => envelope_nonneg a t ε)
      _ ≤ _ := envelope_upper a t W ha
  have hhalf : 2 * (B.card : ℝ) ≤ 2^Fintype.card ι := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (t * D))
    have hsplit : exp (t * D) = exp (D^2 / (2 * V)) * exp (t^2 * V / 2) := by
      rw [← Real.exp_add]
      have hv : V ≠ 0 := ne_of_gt hV
      unfold t
      congr 1
      field_simp
      ring
    calc
      _ = 2 * (B.card * exp (t * D)) := by ring
      _ ≤ 2 * (Fintype.card J * (2 * (2 : ℝ)^Fintype.card ι * exp (t^2 * V / 2))) :=
        mul_le_mul_of_nonneg_left htail (by norm_num)
      _ = (2 : ℝ)^Fintype.card ι * (4 * Fintype.card J * exp (t^2 * V / 2)) := by ring
      _ ≤ (2 : ℝ)^Fintype.card ι * (exp (D^2 / (2 * V)) * exp (t^2 * V / 2)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmargin (Real.exp_pos _).le)
          (by positivity)
      _ = _ := by rw [← hsplit]
  have hnat : 2 * B.card ≤ 2^Fintype.card ι := by exact_mod_cast hhalf
  have hsum : B.card + G.card = 2^Fintype.card ι := by
    rw [show B.card + G.card = (Finset.univ : Finset (ι → Bool)).card from
          Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)]
    simp [Fintype.card_fun]
  exact ⟨G, by omega, fun _ hε => (Finset.mem_filter.mp hε).2⟩

end

end Observation.Signs
