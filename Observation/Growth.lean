module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# Converting finite information bounds to power exponents

The input T is a uniform subpower bound. In the arithmetic application it
bounds divisor counts on active indices. No asymptotic estimate for a query
count is assumed.
-/

namespace Observation.Growth
open Filter

/-- A bound by a constant times D on every fixed positive power suffices for
    domination by arbitrarily small powers of D. -/
theorem subpower (T : ℕ → ℕ)
    (ht : ∀ k : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ D : ℕ, 1 ≤ D → T D ^ k ≤ C * D)
    (η : ℝ) (he : 0 < η) :
    ∀ᶠ D : ℕ in atTop, (T D : ℝ) ≤ (D : ℝ)^η := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / η)
  have hkp : 0 < k := by
    have hp := lt_trans (by positivity : (0 : ℝ) < 2 / η) hk
    exact_mod_cast hp
  obtain ⟨C,hC,h⟩ := ht k
  filter_upwards [eventually_ge_atTop C] with D hd
  have hd1 : 1 ≤ D := by omega
  have d : (1 : ℝ) ≤ D := by exact_mod_cast hd1
  have p : 0 < (D : ℝ) := by linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hkp.ne').mp
  calc
    (T D : ℝ)^k ≤ (D : ℝ)^2 := by
      have hn : (T D)^k ≤ D^2 := (h D hd1).trans (by rw [sq]; exact Nat.mul_le_mul_right _ hd)
      exact_mod_cast hn
    _ = (D : ℝ) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (D : ℝ) ^ (η * k) := by
      apply Real.rpow_le_rpow_of_exponent_le d
      rw [mul_comm]
      push_cast
      exact ((div_lt_iff₀ he).mp hk).le
    _ = _ := Real.rpow_mul_natCast p.le _ _

private theorem log_size (D T : ℕ) (hd : 6 ≤ D) (ht : T ≤ D)
    (η : ℝ) (he : 0 < η) :
    Real.log (((D*T+1)*(2*(D*T)+1) : ℕ) : ℝ) ≤ (5/η) * (D : ℝ)^η := by
  have h1 : 1 ≤ D * D := one_le_mul_of_one_le_of_one_le (by omega) (by omega)
  have harg : (D*T+1)*(2*(D*T)+1) ≤ D^5 := by
    have ha := Nat.mul_le_mul_left D ht
    calc
      _ ≤ (2*(D*D))*(3*(D*D)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * D^4 := by ring
      _ ≤ D * D^4 := Nat.mul_le_mul_right _ hd
      _ = _ := by ring
  have hdpos : 0 < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  calc
    _ ≤ Real.log ((D : ℝ)^5) := Real.log_le_log (by positivity) (by exact_mod_cast harg)
    _ = 5 * Real.log D := by rw [Real.log_pow]; norm_num
    _ ≤ (5/η) * (D : ℝ)^η := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he, Real.rpow_def_of_pos hdpos]
      linarith [Real.add_one_le_exp (Real.log D * η)]

private theorem absorb (S T X Y Z L : ℝ)
    (_hs : 0 ≤ S) (ht : 0 ≤ T) (hx : 1 ≤ X) (hy : 1 ≤ Y) (hz : 0 ≤ Z)
    (hs' : S ≤ 2*X*Y^2) (ht' : T ≤ Y) (hl : L ≤ Z*Y) (hl' : 0 ≤ L)
    (hc : 4*Z + 2 ≤ Y) :
    (2*S*L + 1)*T^3 + 1 ≤ X*Y^7 := by
  have xp : 0 < X := by linarith
  have yp : 0 < Y := by linarith
  have h2 : 1 ≤ X*Y^3 := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hy)
  have h3 : 1 ≤ X*Y^6 := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hy)
  calc
    _ ≤ (2*(2*X*Y^2)*(Z*Y)+1)*Y^3 + 1 := by
      apply add_le_add_left
      apply mul_le_mul _ (pow_le_pow_left₀ ht ht' _) (by positivity) (by positivity)
      apply add_le_add_left
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs' (by norm_num)) hl hl' (by positivity)
    _ ≤ (2*(2*X*Y^2)*(Z*Y)+X*Y^3)*Y^3 + X*Y^6 := by
      exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right h2 _) (by positivity)) h3
    _ = (4*Z+2)*(X*Y^6) := by ring
    _ ≤ Y*(X*Y^6) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = X*Y^7 := by ring


private theorem envelope (T : ℕ → ℕ)
    (ht : ∀ k : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ D : ℕ, 1 ≤ D → T D ^ k ≤ C * D)
    (ε : ℝ) (he : 0 < ε) (b : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ D : ℕ in atTop, ∀ S : ℕ,
       (∀ Y : ℝ, 1 ≤ Y → (T D : ℝ) ≤ Y → (S : ℝ) ≤ 2*(D : ℝ)^b*Y^2) →
       (2 * (S:ℝ) * Real.log (((D*(T D)+1)*(2*(D*(T D))+1):ℕ):ℝ) + 1) * (T D : ℝ)^3 + 1
         ≤ (D:ℝ) ^ (b + ε) := by
  let η := ε / 7
  have heta : 0 < η := by dsimp [η]; positivity
  have hg : Tendsto (fun D : ℕ => (D : ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 6, subpower T ht η heta, subpower T ht 1 zero_lt_one,
    hg.eventually (eventually_ge_atTop (4 * (5 / η) + 2))] with D hd h1 h2 hc
  intro S hs
  have hd1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hd0 : (0 : ℝ) < D := by linarith
  rw [Real.rpow_one] at h2
  have htD : T D ≤ D := by exact_mod_cast h2
  have hy := Real.one_le_rpow hd1 heta.le
  refine (absorb S (T D) ((D : ℝ)^b) ((D : ℝ)^η) (5/η) _
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Real.one_le_rpow hd1 hb) hy
    (by positivity) (hs _ hy h1) h1 (log_size D _ hd htD η heta)
    (Real.log_natCast_nonneg _) hc).trans ?_
  rw [Real.rpow_add hd0, ← Real.rpow_mul_natCast hd0.le]
  have heq : η * ((7 : ℕ) : ℝ) = ε := by dsimp [η]; ring
  rw [heq]

/-- The signed cubic sparsity estimate gives the eventual upper exponent 2/3. -/
theorem signed_upper (T : ℕ → ℕ)
    (ht : ∀ k : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ D : ℕ, 1 ≤ D → T D ^ k ≤ C * D)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ S : ℕ, S^3 ≤ 8*D^2*(T D)^5 →
       (2 * (S:ℝ) * Real.log (((D*(T D)+1)*(2*(D*(T D))+1):ℕ):ℝ) + 1) * (T D : ℝ)^3 + 1
         ≤ (D:ℝ) ^ ((2:ℝ)/3 + ε) := by
  filter_upwards [envelope T ht ε he (2/3) (by norm_num)] with D hD
  intro S hs
  apply hD
  intro Y hy htY
  have hy0 : 0 < Y := by linarith
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : 3 ≠ 0)).mp
  have hpow : ((D : ℝ)^((2 : ℝ)/3))^3 = (D : ℝ)^2 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg D)]
    norm_num
  calc
    (S : ℝ)^3 ≤ 8 * (D : ℝ)^2 * (T D : ℝ)^5 := by exact_mod_cast hs
    _ ≤ 8 * (D : ℝ)^2 * Y^6 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) htY (5 : ℕ)).trans
        (pow_le_pow_right₀ hy (by decide))
    _ = _ := by rw [mul_pow, mul_pow, hpow]; ring

/-- The positive quadratic sparsity estimate gives the eventual upper exponent 1/2. -/
theorem positive_upper (T : ℕ → ℕ)
    (ht : ∀ k : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ D : ℕ, 1 ≤ D → T D ^ k ≤ C * D)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ S : ℕ, S^2 ≤ 4*D →
       (2 * (S:ℝ) * Real.log (((D*(T D)+1)*(2*(D*(T D))+1):ℕ):ℝ) + 1) * (T D : ℝ)^3 + 1
         ≤ (D:ℝ) ^ ((1:ℝ)/2 + ε) := by
  filter_upwards [envelope T ht ε he (1/2) (by norm_num)] with D hD
  intro S hs
  apply hD
  intro Y hy _
  have hy0 : 0 < Y := by linarith
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
  have hpow : ((D : ℝ)^((1 : ℝ)/2))^2 = (D : ℝ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg D)]
    norm_num
  calc
    (S : ℝ)^2 ≤ 4 * (D : ℝ) := by exact_mod_cast hs
    _ ≤ 4 * (D : ℝ) * Y^4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy)
    _ = _ := by rw [mul_pow, mul_pow, hpow]; ring



/-- The finite alphabet-size loss is smaller than every positive power gap. -/
theorem divide_log (β γ : ℝ) (h : γ < β) :
    ∀ᶠ D : ℕ in atTop, ∀ K : ℝ, (D:ℝ)^β ≤ K →
      (D:ℝ)^γ ≤ K / Real.log ((2*D+1:ℕ):ℝ) := by
  let η := (β - γ) / 2
  have heta : 0 < η := by dsimp [η]; linarith
  have hg : Tendsto (fun D : ℕ => (D : ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 6, hg.eventually (eventually_ge_atTop (5 / η))]
    with D hd hc
  intro K hK
  have hd0 : 0 < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hy : 5 / η ≤ (D : ℝ)^η := hc
  have hl : Real.log ((2*D+1 : ℕ) : ℝ) ≤ (D : ℝ)^(β-γ) := by
    calc
      _ ≤ Real.log (((D*1+1)*(2*(D*1)+1):ℕ):ℝ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast (by simp only [mul_one]
                            ; exact Nat.le_mul_of_pos_left _ (by omega) :
          2*D+1 ≤ (D*1+1)*(2*(D*1)+1))
      _ ≤ (5/η) * (D : ℝ)^η := log_size D 1 hd (by omega) η heta
      _ ≤ (D : ℝ)^η * (D : ℝ)^η := mul_le_mul_of_nonneg_right hy (by positivity)
      _ = (D : ℝ)^(β-γ) := by rw [← Real.rpow_add hd0, show η+η = β-γ by dsimp [η]; ring]
  apply (le_div_iff₀ (Real.log_pos (show (1 : ℝ) < ((2*D+1 : ℕ) : ℝ) by
    exact_mod_cast (by omega : 1 < 2*D+1)))).mpr
  calc
    _ ≤ (D:ℝ)^γ * (D:ℝ)^(β-γ) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (D:ℝ)^β := by rw [← Real.rpow_add hd0, add_sub_cancel]
    _ ≤ K := hK

end Observation.Growth
