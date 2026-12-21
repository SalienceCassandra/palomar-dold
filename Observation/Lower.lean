module

public import Observation.PrimeSigns
public import Observation.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section


/-!
# Signed Dold entropy, lower exponent 2/3
The scale k uses all primes through 2^(2k+1), with products of exactly r primes.
The scale of the amplitude is 2^((3r+2)k). Exponential growth absorbs all fixed
polynomial losses from prime counting and binomial coefficients. Taking r large
gives the lower bound for every exponent below 2/3 and all sufficiently large D.
-/
namespace Observation.Signs

open Filter Chebyshev

theorem poly_small (r C : ℕ) :
    ∀ᶠ k : ℕ in atTop, C * k^r ≤ 2^k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt r (by norm_num : 1 < (2 : ℝ)))
  have ht := h.const_mul (C : ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with k hk
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hk
  exact_mod_cast hk.le

theorem scale_primes (k : ℕ) (hk : 1 ≤ k) :
    2^(2*k) ≤ (primesLE (2^(2*k+1))).card * (4*k) := by
  have h := Chebyshev.lower (2^(2*k)) (by positivity)
  rw [← pow_succ', Nat.log_pow (by decide)] at h
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

theorem many_subsets {r s : ℕ} (hs : s + 1 = 2*r) :
    ∀ᶠ k : ℕ in atTop, 2^(s*k) ≤ (primesLE (2^(2*k+1))).card.choose r := by
  filter_upwards [eventually_ge_atTop 1, poly_small 1 (2*r*4),
      poly_small r (r.factorial * 8^r)] with k hk h1 h2
  let m := (primesLE (2^(2*k+1))).card
  have hm : 2^(2*k) ≤ m * (4*k) := scale_primes k hk
  have hr : 2*r ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*k by omega)
    simp only [pow_one, mul_assoc] at h1
    rw [mul_assoc 2 r]
    exact h1.trans ((Nat.pow_le_pow_right (by decide) (by omega : k ≤ 2*k)).trans hm)
  have hsmall : 2^(2*k) ≤ (m + 1 - r) * (8*k) := by
    calc
      _ ≤ m * (4*k) := hm
      _ ≤ (2*(m + 1 - r)) * (4*k) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hbin := Nat.pow_sub_le_descFactorial m r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hbin
  have heq : 2^(s*k) * 2^k = (2^(2*k))^r := by
    rw [← pow_add, ← pow_mul, show s*k+k = (s+1)*k by ring, hs]
    ring
  change 2^(s*k) ≤ m.choose r
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
  calc
    _ = (2^(2*k))^r := heq
    _ ≤ ((m+1-r)*(8*k))^r := Nat.pow_le_pow_left hsmall _
    _ = (m+1-r)^r * (8*k)^r := mul_pow _ _ _
    _ ≤ (r.factorial * m.choose r) * (8*k)^r := Nat.mul_le_mul_right _ hbin
    _ = m.choose r * (r.factorial * 8^r * k^r) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h2

theorem scale_budget {D r k : ℕ} (hk : 5*r + 4 ≤ k)
    (hD : 2^((3*r+2)*k) ≤ D) :
    let z := 2^(2*k+1)
    let m := (primesLE z).card
    (m+2) * (2 * (m.choose r * (z^r)^2)) ≤ D^2 := by
  let z := 2^(2*k+1)
  let m := (primesLE z).card
  have hm : m ≤ z+1 := by
    unfold m primesLE
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have hz : 0 < z := pow_pos (by decide) _
  have hz4 : 4*z = 2^(2*k+3) := by
    unfold z
    rw [show 2*k+3 = 2*k+1+2 by omega, pow_add 2 (2*k+1) 2, mul_comm]
    rfl
  have h1 : m+2 ≤ 2^(2*k+3) := by rw [← hz4]; omega
  have h2 : m.choose r ≤ (2^(2*k+3))^r :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega : m ≤ 2^(2*k+3)) _)
  calc
    _ ≤ 2^(2*k+3) * (2 * ((2^(2*k+3))^r * (z^r)^2)) :=
      Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2))
    _ ≤ (2^((3*r+2)*k))^2 := by
      unfold z
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_succ', ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith
    _ ≤ _ := Nat.pow_le_pow_left hD _

theorem log_family_size {M N k s : ℕ} (hk : 2 ≤ k)
    (hM : 2^((s+1)*k) ≤ M) (hN : 2^M ≤ 2*N) :
    (2 : ℝ)^(s*k) ≤ Real.log N := by
  have hp : 0 < N := by
    by_contra! hz
    have hh : 0 < 2^M := by positivity
    omega
  have hg := Real.log_le_log (show (0 : ℝ) < 2^M by positivity)
    (show (2 : ℝ)^M ≤ 2*N by exact_mod_cast hN)
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hg
  have hl : (1 : ℝ)/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hm : 4 * (2 : ℝ)^(s*k) ≤ M := by
    have hx : (4 : ℕ) ≤ 2^k := Nat.pow_le_pow_right (n := 2) (by decide) hk
    rw [add_mul, one_mul, pow_add, mul_comm] at hM
    exact_mod_cast (Nat.mul_le_mul_right (2^(s*k)) hx).trans hM
  have hpow : (1 : ℝ) ≤ 2^(s*k) := one_le_pow₀ (by norm_num)
  have hc : 0 ≤ (M : ℝ)-1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hl hc]

/-- A lower bound at every dyadic scale, not just along a subsequence. -/
theorem entropy_dyadic {s r : ℕ} (hs : s+2 = 2*r) :
    ∀ᶠ k : ℕ in atTop, ∀ D : ℕ, 2^((3*r+2)*k) ≤ D →
      ∃ F : Finset (ℕ → ℤ), (2 : ℝ)^(s*k) ≤ Real.log F.card ∧
        ∀ w ∈ F, ∃ b, Prefix.Signed id D b ∧ w = Prefix.word id b := by
  filter_upwards [eventually_ge_atTop (5*r+4), many_subsets (s := s+1) hs] with k hk hM
  intro D hD
  let z := 2^(2*k+1)
  let P := primesLE z
  have hr : r ≤ P.card := by
    by_contra! h
    change 2^((s+1)*k) ≤ P.card.choose r at hM
    rw [Nat.choose_eq_zero_of_lt h] at hM
    exact Nat.not_le.mpr (by positivity) hM
  obtain ⟨F,hcard,hF⟩ := dold_family D z (P := P) (fun _ h => (mem_primesLE.mp h).1)
    hr (by unfold z; positivity) (fun _ h => (mem_primesLE.mp h).2) (scale_budget hk hD)
  exact ⟨F, log_family_size (by omega : 2 ≤ k) hM hcard, hF⟩

theorem interpolate {c k s D : ℕ} {β : ℝ} (hb : (c : ℝ) * max β 0 ≤ s - 1)
    (hk : s ≤ k) (hD : 1 ≤ D) (hu : D < 2^(c*(k+1))) :
    (D : ℝ)^β ≤ (2 : ℝ)^(s*k) := by
  calc
    _ ≤ (D : ℝ)^(max β 0) := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hD) (le_max_left _ _)
    _ ≤ ((2 : ℝ)^(c*(k+1)))^(max β 0) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu.le) (le_max_right _ _)
    _ = (2 : ℝ)^(((c*(k+1) : ℕ) : ℝ) * max β 0) :=
      (Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
    _ ≤ (2 : ℝ)^(((s*k : ℕ) : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have hsk : (s : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [mul_le_mul_of_nonneg_right hb (show (0 : ℝ) ≤ k+1 by positivity)]
    _ = _ := Real.rpow_natCast _ _

/-- For every exponent below two thirds and all sufficiently large D,
there is a family of actual infinite signed Dold words with that much
log-cardinality. This conclusion has no analytic, counting, or prime-supply hypotheses. -/
theorem entropy_lower (β : ℝ) (hβ : β < 2/3) :
    ∀ᶠ D : ℕ in atTop, ∃ F : Finset (ℕ → ℤ), (D : ℝ)^β ≤ Real.log F.card ∧
      ∀ w ∈ F, ∃ b, Prefix.Signed id D b ∧ w = Prefix.word id b := by
  let b := max β 0
  have hb : b < 2/3 := max_lt hβ (by norm_num)
  obtain ⟨r₀,hr₀⟩ := exists_nat_gt ((2*b+3)/(2-3*b))
  rw [div_lt_iff₀ (by linarith)] at hr₀
  let r := r₀ + 2
  let s := 2*r₀+2
  let c := 3*r+2
  have he : (c : ℝ) * max β 0 ≤ s - 1 := by
    change (c : ℝ) * b ≤ s - 1
    unfold c s r
    push_cast
    nlinarith
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    (entropy_dyadic (s := s) (r := r) (by unfold s r; omega))
  have hc : 1 < 2^c := one_lt_pow₀ (by decide : 1 < (2 : ℕ))
    (show c ≠ 0 by unfold c; omega)
  filter_upwards [eventually_ge_atTop ((2^c)^(max k₀ s))] with D hD
  let k := Nat.log (2^c) D
  have hkle : max k₀ s ≤ k := Nat.le_log_of_pow_le hc hD
  have hd : 1 ≤ D := (one_le_pow₀ hc.le).trans hD
  have hl : 2^(c*k) ≤ D := by rw [pow_mul]; exact Nat.pow_log_le_self _ (by omega)
  have hu : D < 2^(c*(k+1)) := by rw [pow_mul]; exact Nat.lt_pow_succ_log_self hc _
  obtain ⟨F,hF,hmem⟩ := hk₀ k ((le_max_left _ _).trans hkle) D hl
  exact ⟨F, (interpolate he ((le_max_right _ _).trans hkle) hd hu).trans hF, hmem⟩

end Observation.Signs
