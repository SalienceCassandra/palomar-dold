module

public import Observation.Lower

@[expose] public section


/-!
# Signed entropy lower bound for general polynomial weights

Only eventual upper power bounds and positivity of the weights are needed.
Small exceptional weights are absorbed uniformly in the choice of scale.
-/
namespace Observation.Signs

open Filter Chebyshev

theorem weighted_budget {D r w k : ℕ} (hk : 3*r + 2*w + 4 ≤ k)
    (hD : 2^((r+2*w+2)*k) ≤ D) :
    let z := 2^(2*k+1)
    let m := (primesLE z).card
    (m+2) * (2 * (m.choose r * (z^w)^2)) ≤ D^2 := by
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
    _ ≤ 2^(2*k+3) * (2 * ((2^(2*k+3))^r * (z^w)^2)) :=
      Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2))
    _ ≤ (2^((r+2*w+2)*k))^2 := by
      unfold z
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_succ', ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith
    _ ≤ _ := Nat.pow_le_pow_left hD _

theorem uniform_weight (a : ℕ → ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hw : ∀ᶠ d : ℕ in atTop, (a d : ℝ) ≤ (d : ℝ)^A)
    (r w : ℕ) (hwpos : 1 ≤ w) (hwA : (r : ℝ)*A ≤ w) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, d ≤ (2^(2*k+1))^r → a d ≤ (2^(2*k+1))^w := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw
  filter_upwards [eventually_ge_atTop (∑ d ∈ Finset.range N, a d)] with k hk
  intro d hd
  let z : ℕ := 2^(2*k+1)
  have hz : (1 : ℕ) ≤ z := Nat.one_le_iff_ne_zero.mpr (by unfold z; positivity)
  by_cases h : N ≤ d
  · have he : (a d : ℝ) ≤ (z : ℝ)^w := by
      calc
        _ ≤ (d : ℝ)^A := hN d h
        _ ≤ ((z : ℝ)^r)^A := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hd) hA
        _ = (z : ℝ)^((r : ℝ)*A) := (Real.rpow_natCast_mul (by positivity) _ _).symm
        _ ≤ (z : ℝ)^(w : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hz) hwA
        _ = _ := Real.rpow_natCast _ _
    exact_mod_cast he
  · have ha : a d ≤ k :=
      (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr
        (show d < N by omega))).trans hk
    have hzk : k ≤ z := Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (show k ≤ 2*k+1 by omega))
    exact (ha.trans hzk).trans (by simpa using (Nat.pow_le_pow_right hz hwpos))

theorem weighted_dyadic (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i)
    {s r w : ℕ} (hs : s+2 = 2*r)
    (hw : ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, d ≤ (2^(2*k+1))^r → a d ≤ (2^(2*k+1))^w) :
    ∀ᶠ k : ℕ in atTop, ∀ D : ℕ, 2^((r+2*w+2)*k) ≤ D →
      ∃ F : Finset (ℕ → ℤ), (2 : ℝ)^(s*k) ≤ Real.log F.card ∧
        ∀ x ∈ F, ∃ b, Prefix.Signed a D b ∧ x = Prefix.word a b := by
  filter_upwards [eventually_ge_atTop (3*r+2*w+4), many_subsets (s := s+1) hs, hw]
    with k hk hM hweight
  intro D hD
  let z := 2^(2*k+1)
  let P := primesLE z
  have hr : r ≤ P.card := by
    by_contra! h
    change 2^((s+1)*k) ≤ P.card.choose r at hM
    rw [Nat.choose_eq_zero_of_lt h] at hM
    exact Nat.not_le.mpr (by positivity) hM
  have hw' : ∀ t : Rows P r, a (index t) ≤ z^w := by
    intro t
    apply hweight
    calc
      _ ≤ ∏ _ ∈ t.val, z := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun _ hpt => (mem_primesLE.mp ((Finset.mem_powersetCard.mp t.property).1 hpt)).2)
      _ = _ := by rw [Finset.prod_const, (Finset.mem_powersetCard.mp t.property).2]
  obtain ⟨F,hcard,hF⟩ := prime_family a D (z^w) (P := P)
    (fun _ h => (mem_primesLE.mp h).1) hr ha (by unfold z; positivity)
    hw' (weighted_budget hk hD)
  exact ⟨F, log_family_size (by omega : 2 ≤ k) hM hcard, hF⟩

theorem weighted_parameters (α β : ℝ) (hα : 0 < α) (hβ : β < 2/(2*α+1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r s w : ℕ, s+2 = 2*r ∧ 1 ≤ w ∧
      (r : ℝ)*(α+δ) ≤ w ∧ ((r+2*w+2 : ℕ) : ℝ) * max β 0 ≤ s - 1 := by
  let b := max β 0
  have bpos : 0 ≤ b := le_max_right _ _
  have hb : b * (2*α+1) < 2 := (lt_div_iff₀ (by positivity)).mp (max_lt hβ (by positivity))
  let δ := (2 - b*(2*α+1))/(4*(b+1))
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have heq : δ * (4*(b+1)) = 2 - b*(2*α+1) := div_mul_cancel₀ _ (by positivity)
  have hgap : 0 < 2 - (2*(α+δ)+1)*b := by nlinarith
  obtain ⟨r₀,hr₀⟩ := exists_nat_gt ((6*b+3)/(2-(2*(α+δ)+1)*b))
  rw [div_lt_iff₀ hgap] at hr₀
  let r := r₀ + 2
  let w := ⌈(r : ℝ)*(α+δ)⌉₊ + 1
  refine ⟨δ,hδ,r,2*r₀+2,w,by unfold r; omega,by unfold w; omega,?_,?_⟩
  · unfold w
    push_cast
    exact (Nat.le_ceil _).trans (by linarith)
  · have hc : (w : ℝ) ≤ r*(α+δ)+2 := by
      unfold w
      push_cast
      linarith [Nat.ceil_lt_add_one (show 0 ≤ (r : ℝ)*(α+δ) by positivity)]
    change ((r+2*w+2 : ℕ) : ℝ) * b ≤ ((2*r₀+2 : ℕ) : ℝ) - 1
    unfold r at hc ⊢
    push_cast at hc ⊢
    nlinarith [mul_le_mul_of_nonneg_right hc bpos]

/-- Matching general signed lower exponent under the upper weight hypothesis. -/
theorem weighted_entropy_lower (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i)
    (α : ℝ) (hα : 0 < α)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (a d : ℝ) ≤ (d : ℝ)^(α+ε))
    (β : ℝ) (hβ : β < 2/(2*α+1)) :
    ∀ᶠ D : ℕ in atTop, ∃ F : Finset (ℕ → ℤ), (D : ℝ)^β ≤ Real.log F.card ∧
      ∀ x ∈ F, ∃ b, Prefix.Signed a D b ∧ x = Prefix.word a b := by
  obtain ⟨δ,hδ,r,s,w,hs,hwpos,hwA,he⟩ := weighted_parameters α β hα hβ
  let c := r+2*w+2
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp (weighted_dyadic a ha hs
    (uniform_weight a (α+δ) (by positivity) (hw δ hδ) r w hwpos hwA))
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
