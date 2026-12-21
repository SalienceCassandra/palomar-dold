module

public import Observation.Sparse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# Uniform support exponents for arbitrary real weight-growth exponent
Constants below may depend on a, α and η, never on the amplitude D or the word.
-/
namespace Observation.Weighted
open Finset Filter Prefix Sparse Gram
noncomputable section

theorem tau_growth (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → tau d ≤ C * (d:ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : 0 < k := by
    exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 1 / ε) hk)
  have hke : 1 ≤ ε * k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ he).mp hk).le
  obtain ⟨A,hA,hh⟩ := Divisor.subpower k
  refine ⟨A, by positivity, fun d hd => ?_⟩
  have ht := tau_pos hd.ne'
  apply (pow_le_pow_iff_left₀ ht.le (by positivity) hk0.ne').mp
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  calc
    _ ≤ (A : ℝ) * d := by unfold tau; exact_mod_cast hh d hd
    _ ≤ (A : ℝ)^k * (d : ℝ)^(ε*k) := by
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · exact_mod_cast Nat.le_self_pow hk0.ne' A
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd1 hke
    _ = _ := by rw [Real.rpow_mul_natCast (by positivity),mul_pow]

theorem uniform_weight (a : ℕ → ℕ) (α : ℝ) (ha : ∀ i, 0 < i → 0 < a i)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (d:ℝ)^(α-ε) ≤ (a d : ℝ))
    (η : ℝ) (hη : 0 < η ∧ η < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → (d:ℝ)^(α-η) * tau d ≤ C * a d := by
  have he := half_pos hη.1
  obtain ⟨C,hC,hc⟩ := tau_growth (η/2) he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl (η/2) he)
  let B := ((N:ℝ)+1)^(α-η) * ((N:ℝ)+1)
  refine ⟨max C B, lt_of_lt_of_le hC (le_max_left _ _), fun d hd => ?_⟩
  have hd0 : 0 < (d:ℝ) := by positivity
  by_cases h : N ≤ d
  · calc
      _ ≤ (d:ℝ)^(α-η) * (C * (d:ℝ)^(η/2)) :=
        mul_le_mul_of_nonneg_left (hc d hd) (by positivity)
      _ = C * (d:ℝ)^(α-η/2) := by
        rw [mul_left_comm, ← Real.rpow_add hd0, show α-η+η/2 = α-η/2 by ring]
      _ ≤ _ := mul_le_mul (le_max_left _ _) (hN d h) (by positivity) (hC.le.trans (le_max_left _ _))
  · have hdN : (d:ℝ) ≤ N + (1:ℝ) := by exact_mod_cast (by omega : d ≤ N+1)
    have hu : tau d ≤ (d:ℝ) := by unfold tau; exact_mod_cast Nat.card_divisors_le_self d
    have h1 : (1:ℝ) ≤ a d := by exact_mod_cast ha d hd
    calc
      _ ≤ B := mul_le_mul (Real.rpow_le_rpow hd0.le hdN (sub_nonneg.mpr hη.2.le))
        (hu.trans hdN) (tau_pos hd.ne').le (by positivity)
      _ ≤ max C B := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (hC.le.trans (le_max_left _ _)) h1

/-- At least half of a set of m distinct positive integers are at least m/2. -/
theorem power_count (M : Finset ℕ) (hp : ∀ i ∈ M, 0 < i)
    (γ : ℝ) (hγ : 0 < γ) :
    (M.card : ℝ)^(γ+1) ≤ 2 * (2:ℝ)^γ * ∑ i ∈ M, (i:ℝ)^γ := by
  let B := M.filter (fun i => M.card ≤ 2*i)
  have hcard : (M.card:ℝ) ≤ 2 * (B.card:ℝ) := by exact_mod_cast large_positive M hp
  calc
    _ = (M.card:ℝ) * (M.card:ℝ)^γ := by
      rw [Real.rpow_add_of_nonneg (by positivity) hγ.le zero_le_one, Real.rpow_one,mul_comm]
    _ ≤ (2 * (B.card:ℝ)) * (M.card:ℝ)^γ :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * ∑ _i ∈ B, (M.card:ℝ)^γ := by simp [mul_assoc]
    _ ≤ 2 * ∑ i ∈ B, (2:ℝ)^γ * (i:ℝ)^γ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by norm_num)
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (mem_filter.mp hi).2) hγ.le
    _ = 2 * (2:ℝ)^γ * ∑ i ∈ B, (i:ℝ)^γ := by rw [← mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
      (by positivity)

theorem signed_energy (a : ℕ → ℕ) (α : ℝ) (ha : ∀ i, 0 < i → 0 < a i)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (d:ℝ)^(α-ε) ≤ (a d : ℝ))
    (η : ℝ) (hη : 0 < η ∧ η < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, ∀ b, Signed a D b → ∀ S : Finset ℕ,
    (∀ i, i ∈ S ↔ 0 < i ∧ b i ≠ 0) → ((tops S).card:ℝ)^(2*(α-η)+1) ≤ C * (D:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := uniform_weight a α ha hl η hη
  refine ⟨2 * (2:ℝ)^(2*(α-η)) * C^2, by positivity, fun D b hb S hs => ?_⟩
  let L := (S.sup id).factorial
  have hL : L ≠ 0 := Nat.factorial_ne_zero _
  have hp : ∀ i ∈ S, 0 < i := fun i hi => ((hs i).mp hi).1
  have hsub : S ⊆ L.divisors := fun i hi => Nat.mem_divisors.mpr
    ⟨Nat.dvd_factorial (hp i hi) (le_sup (f := id) hi),hL⟩
  let c := fun i => ((a i : ℤ) * b i : ℤ)
  have hmax : ∀ u ∈ tops S, ∀ i ∈ L.divisors, u ∣ i → i ≠ u → (c i:ℝ) = 0 := by
    intro u hu i hi hui hne
    have hbi : b i = 0 := by
      by_contra hn
      exact hne ((mem_filter.mp hu).2 i ((hs i).mpr ⟨Nat.pos_of_mem_divisors hi,hn⟩) hui).symm
    simp [c,hbi]
  have hval : ∀ v ∈ L.divisors, |∑ i ∈ v.divisors, (c i:ℝ)| ≤ (D:ℝ) := by
    intro v hv
    rw [← Int.cast_sum]
    exact_mod_cast hb v (Nat.pos_of_mem_divisors hv)
  have hE := divisor_bound_unconditional hL (fun i => (c i:ℝ)) (tops S)
    (fun _ hu => hsub (mem_filter.mp hu).1) hmax D hval
  refine (power_count (tops S) (fun i hi => hp i (mem_filter.mp hi).1)
    (2*(α-η)) (by linarith [hη.2])).trans ?_
  rw [mul_assoc (2 * _ : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hE (sq_nonneg C))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hip,hbi⟩ := (hs i).mp (mem_filter.mp hi).1
  have ht := tau_pos hip.ne'
  have hci : (a i:ℝ) ≤ |(c i:ℝ)| := by exact_mod_cast weight_le_mass (a i) _ hbi
  have he : (i:ℝ)^(α-η) ≤ C * |(c i:ℝ) / tau i| := by
    rw [abs_div, abs_of_pos ht, ← mul_div_assoc, le_div_iff₀ ht]
    exact (h i hip).trans (mul_le_mul_of_nonneg_left hci hC.le)
  rw [mul_comm (2:ℝ) (α-η), Real.rpow_mul (by positivity), Real.rpow_two]
  simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (by positivity) he 2

theorem positive_energy (a : ℕ → ℕ) (α : ℝ) (ha : ∀ i, 0 < i → 0 < a i)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (d:ℝ)^(α-ε) ≤ (a d : ℝ))
    (η : ℝ) (hη : 0 < η ∧ η < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, ∀ b, Positive a D b → ∀ S : Finset ℕ,
    (∀ i, i ∈ S ↔ 0 < i ∧ b i ≠ 0) → (S.card:ℝ)^((α-η)+1) ≤ C * (D:ℝ) := by
  obtain ⟨C,hC,h⟩ := uniform_weight a α ha hl η hη
  refine ⟨2 * (2:ℝ)^(α-η) * C, by positivity, fun D b hb S hs => ?_⟩
  let L := (S.sup id).factorial
  have hp : ∀ i ∈ S, 0 < i := fun i hi => ((hs i).mp hi).1
  have hsub : S ⊆ L.divisors := fun i hi => Nat.mem_divisors.mpr
    ⟨Nat.dvd_factorial (hp i hi) (le_sup (f := id) hi),Nat.factorial_ne_zero _⟩
  have hE : (∑ i ∈ S, (a i:ℝ)) ≤ (D:ℝ) := by
    have hE' : (∑ i ∈ S, (a i:ℤ)) ≤ (D:ℤ) := by
      refine le_trans ?_ (le_of_abs_le (hb.1 L (Nat.factorial_pos _)))
      calc
        _ ≤ ∑ i ∈ S, (a i:ℤ)*b i := by
          refine sum_le_sum fun i hi => le_mul_of_one_le_right (by omega) ?_
          have := hb.2 i (hp i hi)
          have := ((hs i).mp hi).2
          omega
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ =>
          mul_nonneg (by simp) (hb.2 _ (Nat.pos_of_mem_divisors hi)))
    exact_mod_cast hE'
  refine (power_count S hp (α-η) (sub_pos.mpr hη.2)).trans ?_
  rw [mul_assoc (2 * _ : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hE hC.le)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have ht : 1 ≤ tau i := by
    have hi' : 1 ≤ i.divisors.card := card_pos.mpr ⟨i,Nat.mem_divisors.mpr ⟨dvd_rfl,(hp i hi).ne'⟩⟩
    unfold tau
    exact_mod_cast hi'
  exact (le_mul_of_one_le_right (by positivity) ht).trans (h i (hp i hi))

end
end Observation.Weighted
