module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# Asymptotic calculus for weighted spectra

The signed energy estimate corresponds to k=2 and the positive mass estimate
to k=1. A common argument gives the support exponent k/(kα+1) for any k>0.
-/

namespace Observation.WeightedGrowth
open Filter

theorem support (T : ℕ → ℕ)
    (ht : ∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop, (T D : ℝ) ≤ (D:ℝ)^η)
    (α : ℝ) (ha : 0 < α) (k : ℝ) (hk : 0 < k) (ε : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < α ∧ ∀ C : ℝ, 0 < C →
      ∀ᶠ D : ℕ in atTop, ∀ M S : ℕ,
       (M:ℝ)^(k*(α-η)+1) ≤ C * (D:ℝ)^k →
       S ≤ M*T D → (S:ℝ) ≤ (D:ℝ)^(k/(k*α+1)+ε) := by
  let β := k / (k*α+1)
  have hb : 0 < β := by dsimp [β]; positivity
  let η := min (α/2) ((ε/4)/(k*(β+ε/2)))
  have hp : 0 < η := lt_min (by positivity) (by positivity)
  have hu : η < α := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη : η * (k*(β+ε/2)) ≤ ε/4 :=
    (le_div_iff₀ (by positivity : 0 < k*(β+ε/2))).mp (min_le_right _ _)
  have hβ : β * (k*α+1) = k := div_mul_cancel₀ _ (by positivity)
  have hgap : ε/4 + k ≤ (β + ε/2) * (k*(α-η)+1) := by
    linarith only [hη,hβ, he, mul_pos (mul_pos he hk) ha]
  refine ⟨η,hp,hu,?_⟩
  intro C _
  have hg : Tendsto (fun D : ℕ => (D : ℝ)^(ε/4)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht (ε/2) (by positivity),
    hg.eventually (eventually_ge_atTop C)] with D hd hT hc
  intro M S hm hs
  have hd1 : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < D := by linarith
  have hpos : 0 < k*(α-η)+1 := by have hp' := sub_pos.mpr hu; positivity
  have hM : (M:ℝ) ≤ (D:ℝ)^(β + ε/2) := by
    apply (Real.rpow_le_rpow_iff (Nat.cast_nonneg _) (by positivity) hpos).mp
    calc
      _ ≤ C * (D:ℝ)^k := hm
      _ ≤ (D:ℝ)^(ε/4) * (D:ℝ)^k := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (D:ℝ)^(ε/4+k) := (Real.rpow_add hd0 _ _).symm
      _ ≤ (D:ℝ)^((β+ε/2)*(k*(α-η)+1)) :=
        Real.rpow_le_rpow_of_exponent_le hd1 hgap
      _ = _ := Real.rpow_mul hd0.le _ _
  calc
    (S:ℝ) ≤ (M:ℝ)*(T D:ℝ) := by exact_mod_cast hs
    _ ≤ (D:ℝ)^(β+ε/2) * (D:ℝ)^(ε/2) := mul_le_mul hM hT (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hd0, show β+ε/2+ε/2 = β+ε by ring]

theorem signed_support (T : ℕ → ℕ)
    (ht : ∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop, (T D : ℝ) ≤ (D:ℝ)^η)
    (α : ℝ) (ha : 0 < α) (ε : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < α ∧ ∀ C : ℝ, 0 < C →
      ∀ᶠ D : ℕ in atTop, ∀ M S : ℕ,
       (M:ℝ)^(2*(α-η)+1) ≤ C * (D:ℝ)^2 →
       S ≤ M*T D → (S:ℝ) ≤ (D:ℝ)^(2/(2*α+1)+ε) := by
  have hs : ∀ x : ℝ, x^(2:ℝ) = x^2 := fun _ => by norm_num
  simpa only [hs] using support T ht α ha 2 (by norm_num) ε he

theorem positive_support (T : ℕ → ℕ)
    (ht : ∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop, (T D : ℝ) ≤ (D:ℝ)^η)
    (α : ℝ) (ha : 0 < α) (ε : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < α ∧ ∀ C : ℝ, 0 < C →
      ∀ᶠ D : ℕ in atTop, ∀ M S : ℕ,
       (M:ℝ)^((α-η)+1) ≤ C * (D:ℝ) →
       S ≤ M*T D → (S:ℝ) ≤ (D:ℝ)^(1/(α+1)+ε) := by
  simpa only [Real.rpow_one,one_mul] using support T ht α ha 1 (by norm_num) ε he


private theorem log_size (D r : ℕ) (hd : 6 ≤ D) (η : ℝ) (he : 0 < η) :
    Real.log (((D^r+1)*(2*D^r+1) : ℕ) : ℝ) ≤ ((↑(2*r+1 : ℕ) : ℝ)/η) * (D : ℝ)^η := by
  have h1 : 1 ≤ D^r := one_le_pow₀ (by omega)
  have harg : (D^r+1)*(2*D^r+1) ≤ D^(2*r+1) := by
    calc
      _ ≤ (2*D^r)*(3*D^r) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * (D^r)^2 := by ring
      _ ≤ D * (D^r)^2 := Nat.mul_le_mul_right _ hd
      _ = _ := by rw [← pow_mul, mul_comm r 2, pow_succ']
  have hdpos : 0 < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  calc
    _ ≤ Real.log ((D : ℝ)^(2*r+1)) := Real.log_le_log (by positivity) (by exact_mod_cast harg)
    _ = ↑(2*r+1 : ℕ) * Real.log D := Real.log_pow _ _
    _ ≤ ((↑(2*r+1 : ℕ) : ℝ)/η) * (D : ℝ)^η := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he, mul_assoc, Real.rpow_def_of_pos hdpos]
      exact mul_le_mul_of_nonneg_left
        (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)) (by positivity)

private theorem absorb (S T X Y Z L : ℝ)
    (ht : 0 ≤ T) (hx : 1 ≤ X) (hy : 1 ≤ Y) (hz : 0 ≤ Z)
    (hs' : S ≤ X) (ht' : T ≤ Y) (hl : L ≤ Z*Y) (hl' : 0 ≤ L)
    (hc : 2*Z + 2 ≤ Y) :
    (2*S*L + 1)*T^3 + 1 ≤ X*Y^5 := by
  have xp : 0 < X := by linarith
  have yp : 0 < Y := by linarith
  have h2 : 1 ≤ X*Y := one_le_mul_of_one_le_of_one_le hx hy
  have h3 : 1 ≤ X*Y^4 := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hy)
  calc
    _ ≤ (2*X*(Z*Y)+1)*Y^3 + 1 := by
      apply add_le_add_left
      apply mul_le_mul _ (pow_le_pow_left₀ ht ht' _) (by positivity) (by positivity)
      apply add_le_add_left
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs' (by norm_num)) hl hl' (by positivity)
    _ ≤ (2*X*(Z*Y)+X*Y)*Y^3 + X*Y^4 :=
      add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right h2 _) (by positivity)) h3
    _ = (2*Z+2)*(X*Y^4) := by ring
    _ ≤ Y*(X*Y^4) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = X*Y^5 := by ring

theorem upper (r : ℕ) (T : ℕ → ℕ)
    (ht : ∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop, (T D : ℝ) ≤ (D:ℝ)^η)
    (β : ℝ) (hβ : 0 < β) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ S : ℕ, (S : ℝ) ≤ (D : ℝ)^(β+ε/2) →
       (2 * (S:ℝ) * Real.log (((D^r+1)*(2*D^r+1):ℕ):ℝ) + 1) * (T D : ℝ)^3 + 1
         ≤ (D:ℝ) ^ (β + ε) := by
  let η := ε / 10
  have heta : 0 < η := by dsimp [η]; positivity
  have hg : Tendsto (fun D : ℕ => (D : ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 6, ht η heta,
    hg.eventually (eventually_ge_atTop (2 * ((↑(2*r+1 : ℕ) : ℝ)/η) + 2))] with D hd h1 hc
  intro S hs
  have hd1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hd0 : (0 : ℝ) < D := by linarith
  have hy := Real.one_le_rpow hd1 heta.le
  refine (absorb S (T D) ((D : ℝ)^(β+ε/2)) ((D : ℝ)^η) ((↑(2*r+1 : ℕ) : ℝ)/η) _
    (Nat.cast_nonneg _) (Real.one_le_rpow hd1 (by positivity)) hy
    (by positivity) hs h1 (log_size D r hd η heta)
    (Real.log_natCast_nonneg _) hc).trans ?_
  rw [← Real.rpow_mul_natCast hd0.le, ← Real.rpow_add hd0]
  have heq : β + ε/2 + η * ((5 : ℕ) : ℝ) = β + ε := by dsimp [η]; ring
  rw [heq]

end Observation.WeightedGrowth
