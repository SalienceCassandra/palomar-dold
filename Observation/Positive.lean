module

public import Observation.Prefix
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-! # Lower entropy from nonnegative weighted divisor pulses
Section 8. The construction gives a finite family of complete infinite words.
-/

namespace Observation.Positive
open Finset Filter
open scoped Classical

def bits (T : Finset ℕ) (n : ℕ) : ℤ := if n ∈ T then 1 else 0

theorem admissible (a : ℕ → ℕ) (D : ℕ) (T : Finset ℕ)
    (hT : ∑ i ∈ T, a i ≤ D) : Prefix.Positive a D (bits T) := by
  have hnn : ∀ n, 0 < n → 0 ≤ bits T n := by
    intro n _
    unfold bits
    split <;> decide
  refine ⟨?_, hnn⟩
  intro n _
  rw [abs_of_nonneg (Prefix.word_nonneg _ _ hnn _)]
  unfold Prefix.word bits
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hsub : (n.divisors.filter (fun i => i ∈ T)) ⊆ T :=
    fun _ h => (Finset.mem_filter.mp h).2
  have hs : ∑ i ∈ n.divisors.filter (fun i => i ∈ T), a i ≤ D :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans hT
  exact_mod_cast hs

/-- Every subset of a positive index set whose entire weight fits the budget
gives a distinct amplitude-bounded infinite word. -/
theorem family (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i)
    (D : ℕ) (S : Finset ℕ) (hs : ∀ i ∈ S, 0 < i) (hS : ∑ i ∈ S, a i ≤ D) :
    ∃ F : Finset (ℕ → ℤ), F.card = 2^S.card ∧
      ∀ w ∈ F, ∃ b, Prefix.Positive a D b ∧ w = Prefix.word a b := by
  let f := fun T => Prefix.word a (bits T)
  refine ⟨S.powerset.image f, ?_, ?_⟩
  · rw [← Finset.card_powerset, Finset.card_image_iff]
    intro T hT U hU he
    have ht := Finset.mem_powerset.mp hT
    have hu := Finset.mem_powerset.mp hU
    ext i
    by_cases h : i ∈ S
    · have hi := Prefix.unique_expansion a ha (bits T) (bits U) i (hs _ h)
        (fun j _ _ => congrFun he j)
      by_cases ht : i ∈ T <;> by_cases hu : i ∈ U <;> simp [bits, ht, hu] at hi ⊢
    · have h1 : i ∉ T := fun hi => h (ht hi)
      have h2 : i ∉ U := fun hi => h (hu hi)
      simp [h1,h2]
  · intro w hw
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hw
    have hsum : ∑ i ∈ T, a i ≤ D :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powerset.mp hT)
        (fun _ _ _ => Nat.zero_le _)).trans hS
    exact ⟨bits T, admissible _ _ _ hsum, rfl⟩

theorem square_family (D : ℕ) :
    ∃ F : Finset (ℕ → ℤ), F.card = 2^D.sqrt ∧
      ∀ w ∈ F, ∃ b, Prefix.Positive id D b ∧ w = Prefix.word id b := by
  have hcard : (Finset.Icc 1 D.sqrt).card = D.sqrt := by simp
  have hs : ∑ i ∈ Finset.Icc 1 D.sqrt, id i ≤ D := by
    apply (Finset.sum_le_card_nsmul _ _ D.sqrt (fun i hi => (Finset.mem_Icc.mp hi).2)).trans
    rw [hcard, smul_eq_mul]
    exact Nat.sqrt_le D
  simpa only [hcard] using family id (fun _ hi => hi) D
    (Finset.Icc 1 D.sqrt) (fun _ hi => (Finset.mem_Icc.mp hi).1) hs

theorem entropy_lower (β : ℝ) (hβ : β < 1/2) :
    ∀ᶠ D : ℕ in atTop, ∃ F : Finset (ℕ → ℤ), (D : ℝ)^β ≤ Real.log F.card ∧
      ∀ w ∈ F, ∃ b, Prefix.Positive id D b ∧ w = Prefix.word id b := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun D : ℕ => (D : ℝ) ^ ((1:ℝ)/2 - β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2/Real.log 2)),
    eventually_gt_atTop 0] with D hD hpos
  obtain ⟨F,hF,hW⟩ := square_family D
  refine ⟨F, ?_, hW⟩
  rw [hF, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr hpos
  have hr : Real.sqrt D < (D.sqrt.succ : ℝ) := by
    apply (Real.sqrt_lt' (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr
    exact_mod_cast Nat.lt_succ_sqrt' D
  rw [Nat.cast_succ] at hr
  have h1 : (1:ℝ) ≤ D.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr hpos
  have h2 : Real.sqrt D ≤ 2 * (D.sqrt : ℝ) := by linarith
  change 2 / Real.log 2 ≤ (D:ℝ)^((1:ℝ)/2 - β) at hD
  rw [Real.rpow_sub hD', ← Real.sqrt_eq_rpow] at hD
  have h3 := (div_le_div_iff₀ hlog (Real.rpow_pos_of_pos hD' β)).mp hD
  have h4 := mul_le_mul_of_nonneg_right h2 hlog.le
  linarith only [h3, h4]

end Observation.Positive
