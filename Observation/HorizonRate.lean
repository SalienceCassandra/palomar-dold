module

public import Observation.Horizon
public import Observation.Growth

@[expose] public section


/-!
# Necessity of the one-third power in the logarithmic horizon

This proof uses the full central-binomial coefficient bound on the product
along the constant branch. The constant 2 log 2 below does not require the
prime number theorem.
-/

namespace Observation.Horizon
open Filter

theorem cost {D q : ℕ} (p : Tree D q) (hr : Recovers p) (hD : 0 < D)
    (H : ℕ) (hH : 0 < H) (hf : OnFlat H p) :
    (2 * Real.log 2) * D - Real.log (2 * (D:ℝ)) ≤ (q:ℝ) * Real.log H := by
  have h : 4^D ≤ 2*D*H^q :=
    (Nat.four_pow_le_two_mul_self_mul_centralBinom D hD).trans
      (Nat.mul_le_mul_left _ ((Nat.le_of_dvd (product_pos p) (central_dvd p hr hD)).trans
        (product_le p H hH hf)))
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 4^D)
    (by exact_mod_cast h : (4:ℝ)^D ≤ 2*D*(H:ℝ)^q)
  rw [Real.log_pow,show (4:ℝ) = 2^2 by norm_num,Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow] at hl
  push_cast at hl
  linarith

theorem asymptotic_cost (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ {q : ℕ} (p : Tree D q), Recovers p →
      ∀ H : ℕ, 0 < H → OnFlat H p →
      (2 * Real.log 2 - ε) * D ≤ (q:ℝ) * Real.log H := by
  have hxTop : Tendsto (fun D : ℕ => 2 * (D:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [eventually_gt_atTop 0, hxTop.eventually (Real.isLittleO_log_id_atTop.def
    (by positivity : 0 < ε / 2))] with D hd h
  intro q p hrec H hH hf
  apply le_trans _ (cost p hrec hd H hH hf)
  change ‖Real.log (2*(D:ℝ))‖ ≤ ε/2 * ‖2*(D:ℝ)‖ at h
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)] at h
  linarith [(le_abs_self _).trans h]

/-- General query–horizon trade-off. Both exponents may be arbitrary real
numbers as long as their sum is strictly below one. -/
theorem exponent_tradeoff (a b : ℝ) (hab : a + b < 1) :
    ∀ᶠ D : ℕ in atTop, ∀ {q : ℕ} (p : Tree D q), Recovers p →
      (q:ℝ) ≤ (D:ℝ)^a → ∀ H : ℕ, 0 < H → OnFlat H p → (D:ℝ)^b ≤ Real.log H := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htop : Tendsto (fun D : ℕ => (D:ℝ)^(1-(a+b))) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, htop.eventually (eventually_ge_atTop (1/Real.log 2))]
    with D hd h
  intro q p hr hq H hH hf
  have hp : (0:ℝ) < D := by positivity
  have hlog : 0 ≤ Real.log H := Real.log_natCast_nonneg _
  have fac : 1 ≤ (D:ℝ)^(1-(a+b)) * Real.log 2 := (div_le_iff₀ hl).mp h
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp a)
  calc
    (D:ℝ)^a * (D:ℝ)^b = (D:ℝ)^(a+b) := (Real.rpow_add hp _ _).symm
    _ ≤ (D:ℝ)^(a+b) * ((D:ℝ)^(1-(a+b)) * Real.log 2) :=
      le_mul_of_one_le_right (by positivity) fac
    _ = (D:ℝ) * Real.log 2 := by
      rw [← mul_assoc,← Real.rpow_add hp,add_sub_cancel,Real.rpow_one]
    _ ≤ (q:ℝ) * Real.log H := log_lower p hr hd H hH hf
    _ ≤ (D:ℝ)^a * Real.log H := mul_le_mul_of_nonneg_right hq hlog

theorem one_third (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ {q : ℕ} (p : Tree D q), Recovers p →
      (q:ℝ) ≤ (D:ℝ)^(2/3+ε/2) → ∀ H : ℕ, 0 < H → OnFlat H p →
      (D:ℝ)^(1/3-ε) ≤ Real.log H :=
  exponent_tradeoff (2/3+ε/2) (1/3-ε) (by linarith)

end Observation.Horizon
