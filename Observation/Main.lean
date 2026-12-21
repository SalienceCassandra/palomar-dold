module

public import Observation.Family
public import Observation.Growth
public import Observation.Lower
public import Observation.Positive
public import Observation.Design

@[expose] public section


/-! # End-to-end sampling exponents for the two ordinary classes
The result is stated using two-sided powers with arbitrary slack, and all
sufficiently large *integer* amplitudes. Logs in this file are natural. -/
namespace Observation.Family
open Filter Finset Prefix Sparse
noncomputable section

def exponent (pos : Bool) : ℝ := if pos then 1/2 else 2/3

theorem entropy_ge_family {D : ℕ} {pos : Bool} {β : ℝ} (hD : 1 ≤ D)
    (h : ∃ F : Finset (ℕ → ℤ), (D : ℝ)^β ≤ Real.log F.card ∧
      ∀ w ∈ F, ∃ b, allowed D pos b ∧ w = word id b) : (D : ℝ)^β ≤ entropy D pos := by
  obtain ⟨F,hf,hm⟩ := h
  have hp : (0:ℝ) < F.card := by
    by_contra! hle
    have hz := le_antisymm hle (Nat.cast_nonneg _)
    rw [hz,Real.log_zero] at hf
    have : 0 < (D:ℝ) := by exact_mod_cast hD
    exact (not_lt.mpr hf) (Real.rpow_pos_of_pos this _)
  let f : ↥F → Words D pos := fun x => ⟨x.val, hm x.val x.property⟩
  have hi : Function.Injective f := fun x y he => Subtype.ext (congrArg (fun z : Words D pos => z.val) he)
  have hn := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe] at hn
  exact hf.trans (Real.log_le_log hp (by exact_mod_cast hn))

theorem entropy_lower (pos : Bool) (β : ℝ) (hβ : β < exponent pos) :
    ∀ᶠ D : ℕ in atTop, (D : ℝ)^β ≤ entropy D pos := by
  cases pos
  · filter_upwards [eventually_ge_atTop 1, Signs.entropy_lower β hβ] with D hd h
    exact entropy_ge_family hd h
  · filter_upwards [eventually_ge_atTop 1, Observation.Positive.entropy_lower β hβ] with D hd h
    exact entropy_ge_family hd h

theorem integer_budget {K B T : ℝ} (hK : 0 ≤ K) (hT : 1 ≤ T)
    (hB : (2*K+1)*T^3+1 ≤ B) :
    K ≤ B ∧ ∃ q : ℕ, (q:ℝ) ≤ B ∧ 2*K < (q:ℝ)*(1/T^3) := by
  let q : ℕ := ⌈(2*K+1)*T^3⌉₊
  have h1 : 1 ≤ T^3 := one_le_pow₀ hT
  have h2 : 0 < T^3 := zero_lt_one.trans_le h1
  have h3 := le_mul_of_one_le_right (show 0 ≤ 2*K+1 by linarith) h1
  refine ⟨by linarith, q, ?_, ?_⟩
  · exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ (2*K+1)*T^3)).le.trans hB
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ h2]
  exact lt_of_lt_of_le (by nlinarith : 2*K*T^3 < (2*K+1)*T^3) (Nat.le_ceil _)

theorem upper_budget (pos : Bool) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop,
    (2*entropy D pos+1)*(cap D:ℝ)^3+1 ≤ (D:ℝ)^(exponent pos+ε) := by
  have h : ∀ᶠ D : ℕ in atTop,
      (2*bound D pos+1)*(cap D:ℝ)^3+1 ≤ (D:ℝ)^(exponent pos+ε) := by
    cases pos
    · filter_upwards [Growth.signed_upper cap cap_small ε he] with D hu
      simpa only [bound,← mul_assoc, exponent,Bool.false_eq_true, ite_false] using
        hu _ (signed_sparsity D)
    · filter_upwards [Growth.positive_upper cap cap_small ε he] with D hu
      simpa only [bound,← mul_assoc, exponent,ite_true] using hu _ (positive_sparsity D)
  filter_upwards [h] with D hd
  have h' := mul_le_mul_of_nonneg_right
    (show 2*entropy D pos+1 ≤ 2*bound D pos+1 by linarith [entropy_le D pos])
    (show 0 ≤ (cap D : ℝ)^3 by positivity)
  linarith

theorem fixed_upper (pos : Bool) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, entropy D pos ≤ (D:ℝ)^(exponent pos + ε) ∧
      ∃ q : ℕ, (q:ℝ) ≤ (D:ℝ)^(exponent pos + ε) ∧ Fixed D pos q := by
  filter_upwards [eventually_ge_atTop 1,upper_budget pos ε he] with D hd h
  have ht := cap_pos hd
  obtain ⟨hl,q,hq,ht'⟩ := integer_budget (entropy_nonneg D pos)
    (by exact_mod_cast ht : (1:ℝ) ≤ cap D) h
  obtain ⟨f,hf,hsep⟩ := Design.dold ht (fun _ hi ha => cap_le hi ha) coeff
    (fun x : Words D pos => signed x) exists_difference ht'
  refine ⟨hl,q,hq,f,hf,fun x y hne => ?_⟩
  rw [eq_word x,eq_word y]
  exact hsep x y hne

theorem lower_depth (pos : Bool) (γ : ℝ) (hg : γ < exponent pos) :
    ∀ᶠ D : ℕ in atTop, ∀ q : ℕ, Adaptive D pos q → (D : ℝ)^γ ≤ (q:ℝ) := by
  let β := (exponent pos+γ)/2
  have h₁ : γ < β := by unfold β; linarith
  have h₂ : β < exponent pos := by unfold β; linarith
  filter_upwards [eventually_ge_atTop 1,entropy_lower pos β h₂,Growth.divide_log β γ h₁]
    with D hd hl h
  exact fun _ ha => (h _ hl).trans (adaptive_cost hd ha)

/-- All three exponents in one statement. False means signed and true means
nonnegative. The lower bound allows arbitrary adaptive branching and early stops. -/
theorem observation_exponents (pos : Bool) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop,
      ((D:ℝ)^(exponent pos-ε) ≤ entropy D pos ∧ entropy D pos ≤ (D:ℝ)^(exponent pos+ε)) ∧
      (∃ q : ℕ, (q:ℝ) ≤ (D:ℝ)^(exponent pos+ε) ∧ Fixed D pos q ∧ Adaptive D pos q) ∧
      (∀ q : ℕ, Fixed D pos q ∨ Adaptive D pos q → (D:ℝ)^(exponent pos-ε) ≤ (q:ℝ)) := by
  filter_upwards [entropy_lower pos (exponent pos-ε) (by linarith),
    fixed_upper pos ε he,lower_depth pos (exponent pos-ε) (by linarith)] with D hh hu hc
  obtain ⟨he',q,hq,hf⟩ := hu
  exact ⟨⟨hh,he'⟩,⟨q,hq,hf,fixed_adaptive hf⟩,fun q h => hc q (h.elim fixed_adaptive id)⟩

end
end Observation.Family
