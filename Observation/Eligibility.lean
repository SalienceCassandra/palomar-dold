module

public import Observation.Divisor
public import Observation.Growth

@[expose] public section


/-!
# Uniform coverage of potentially active weighted indices

A polynomial index bound and a common subpower divisor bound are consequences of
the eventual lower weight hypothesis. This proof includes the finite exceptions.
-/

namespace Observation.Eligibility
open Finset Filter

def envelope (r D : ℕ) := (Icc 1 (D^r)).sup (fun d => d.divisors.card)

theorem envelope_le {d r D : ℕ} (hd : 0 < d) (hd' : d ≤ D^r) :
    d.divisors.card ≤ envelope r D :=
  le_sup (f := fun i : ℕ => i.divisors.card) (mem_Icc.mpr ⟨hd,hd'⟩)

theorem envelope_pos (r : ℕ) {D : ℕ} (hD : 1 ≤ D) : 0 < envelope r D := by
  have h := envelope_le (d:=1) (by decide) (one_le_pow₀ hD (n:=r))
  simp at h; omega

theorem envelope_small (r : ℕ) (hr : 1 ≤ r) (η : ℝ) (he : 0 < η) :
    ∀ᶠ D : ℕ in atTop, (envelope r D : ℝ) ≤ (D : ℝ)^η := by
  apply Growth.subpower _ _ η he
  intro k
  obtain ⟨C,hC,h⟩ := Divisor.subpower (k*r)
  refine ⟨C,hC,?_⟩
  intro D hD
  obtain ⟨i,hi,hi'⟩ := exists_mem_eq_sup (Icc 1 (D^r)) (show (Icc 1 (D^r)).Nonempty from
    ⟨1,mem_Icc.mpr ⟨le_rfl, one_le_pow₀ hD⟩⟩) (fun i => i.divisors.card)
  obtain ⟨hip,hdi⟩ := mem_Icc.mp hi
  rw [envelope,hi']
  apply (Nat.pow_le_pow_iff_left (show r ≠ 0 by omega)).mp
  rw [← pow_mul, mul_pow]
  exact (h i hip).trans (Nat.mul_le_mul
    (by simpa using Nat.pow_le_pow_right hC hr) hdi)

theorem polynomial (a : ℕ → ℕ) (α : ℝ) (hα : 0 < α)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (d:ℝ)^(α-ε) ≤ (a d : ℝ))
    (r : ℕ) (hr : 1 ≤ r) (hra : 1 ≤ α/2 * r) :
    ∀ᶠ D : ℕ in atTop, ∀ d : ℕ, 0 < d → a d ≤ D * d.divisors.card → d ≤ D^r := by
  have hτ := Growth.subpower (fun d => d.divisors.card) Divisor.subpower
    (α/4) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hl (α/4) (by positivity)).and hτ)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with D hD hD1
  intro d hd he
  by_cases hexc : d < N
  · exact (hexc.le.trans hD).trans (by simpa using Nat.pow_le_pow_right hD1 hr)
  obtain ⟨h1,h2⟩ := hN d (le_of_not_gt hexc)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0 : ℝ) < d := by linarith
  have h3 : (d : ℝ)^(α/2) ≤ D := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hdp (α/4))
    rw [← Real.rpow_add hdp, show α/2+α/4 = α-α/4 by ring]
    exact h1.trans ((show (a d : ℝ) ≤ D * (d.divisors.card : ℝ) by exact_mod_cast he).trans
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)))
  have hg : (d : ℝ) ≤ (D : ℝ)^r := by
    calc
      _ = (d : ℝ)^(1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (d : ℝ)^(α/2*r) := Real.rpow_le_rpow_of_exponent_le hd1 hra
      _ = ((d : ℝ)^(α/2))^r := Real.rpow_mul_natCast hdp.le _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 _
  exact_mod_cast hg

theorem cover (a : ℕ → ℕ) (α : ℝ) (hα : 0 < α)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (d:ℝ)^(α-ε) ≤ (a d : ℝ)) :
    ∃ (r : ℕ) (T : ℕ → ℕ), (∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop, (T D : ℝ) ≤ (D:ℝ)^η) ∧
      ∀ᶠ D : ℕ in atTop, 0 < T D ∧ ∀ d : ℕ, 0 < d → a d ≤ D * d.divisors.card →
        d ≤ D^r ∧ d.divisors.card ≤ T D ∧ D*d.divisors.card ≤ D^r := by
  obtain ⟨r₀,hr₀⟩ := exists_nat_gt (2/α)
  rw [div_lt_iff₀ hα] at hr₀
  let r := r₀+2
  have hr : 1 ≤ r := by unfold r; omega
  have hra : 1 ≤ α/2 * r := by unfold r; push_cast; nlinarith
  refine ⟨r,envelope r,envelope_small r hr,?_⟩
  filter_upwards [polynomial a α hα hl r hr hra, envelope_small r hr 1 (by norm_num),
      eventually_ge_atTop 1] with D hb hτ hD
  rw [Real.rpow_one] at hτ
  have he : envelope r D ≤ D := by exact_mod_cast hτ
  refine ⟨envelope_pos r hD,?_⟩
  intro d hd h
  have hh := hb d hd h
  have hc := envelope_le hd hh
  refine ⟨hh,hc,?_⟩
  calc
    _ ≤ D*D := Nat.mul_le_mul_left _ (hc.trans he)
    _ = D^2 := (sq _).symm
    _ ≤ _ := Nat.pow_le_pow_right hD (by unfold r; omega)

end Observation.Eligibility
