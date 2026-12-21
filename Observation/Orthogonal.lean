module

public import Observation.Gram

@[expose] public section


/-!
# Explicit arithmetic orthogonalization

Every assertion here uses the finite measure of Gram.lean.  The primal and dual
summation identities give both orthonormality and a constructive spanning result
on the divisor grid.  Multiplicativity reduces the sup bound to one prime chain.
-/
namespace Observation.Orthogonal
open Observation.Gram Finset ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section

/-- The function on divisor indices associated to a fixed observation v. -/
def pulses (v : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => pulse d v, by simp [pulse, tau]⟩

lemma pulse_multiplicative (v : ℕ) : IsMultiplicative (pulses v) := by
  constructor
  · change pulse 1 v = 1
    simp [pulse, tau]
  intro m n hmn
  change pulse (m*n) v = pulse m v * pulse n v
  have hiff : m * n ∣ v ↔ m ∣ v ∧ n ∣ v :=
    ⟨fun h => ⟨(dvd_mul_right m n).trans h,(dvd_mul_left n m).trans h⟩,
      fun h => hmn.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hm : m ∣ v <;> by_cases hn : n ∣ v <;>
    simp [pulse, hiff, hm, hn, tau, hmn.card_divisors_mul]

/-- Inverse divisor transform of the normalized pulse. -/
def dual (v : ℕ) : ArithmeticFunction ℝ := pulses v * ArithmeticFunction.moebius
def psi (d v : ℕ) : ℝ := dual v d

theorem dual_multiplicative (v : ℕ) : IsMultiplicative (dual v) :=
  (pulse_multiplicative v).mul isMultiplicative_moebius.intCast

theorem recover_pulse (d v : ℕ) :
    (∑ u ∈ d.divisors, psi u v) = pulse d v := by
  change (∑ u ∈ d.divisors, dual v u) = pulses v d
  rw [← coe_mul_zeta_apply, dual, mul_assoc, coe_moebius_mul_coe_zeta, mul_one]

theorem prime_step (v : ℕ) {q : ℕ} (hq : q.Prime) (e : ℕ) :
    psi (q^(e+1)) v = pulse (q^(e+1)) v - pulse (q^e) v := by
  rw [← recover_pulse, ← recover_pulse (q^e), Nat.sum_divisors_prime_pow hq,
      Nat.sum_divisors_prime_pow hq, sum_range_succ]
  ring

lemma pulse_bounds (d v : ℕ) : 0 ≤ pulse d v ∧ pulse d v ≤ tau d := by
  have ht : 0 ≤ tau d := Nat.cast_nonneg _
  unfold pulse
  split <;> exact ⟨by first | exact ht | exact le_rfl, by first | exact ht | exact le_rfl⟩

theorem sup_bound (d v : ℕ) : |psi d v| ≤ tau d := by
  refine Nat.recOnPrimeCoprime (motive := fun i => |psi i v| ≤ tau i) ?_ ?_ ?_ d
  · simp [psi, tau]
  · intro q n hq
    cases n with
    | zero =>
      rw [pow_zero, psi, (dual_multiplicative v).map_one]
      simp [tau]
    | succ e =>
      rw [prime_step v hq e, abs_le]
      have h1 := pulse_bounds (q^e) v
      have h2 := pulse_bounds (q^(e+1)) v
      have hle : tau (q^e) ≤ tau (q^(e+1)) := by
        unfold tau
        exact Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd
          (pow_ne_zero _ hq.ne_zero) (pow_dvd_pow q (Nat.le_succ e))))
      constructor <;> linarith
  · intro a b _ _ hab ha hb
    change |dual v (a*b)| ≤ tau (a*b)
    rw [(dual_multiplicative v).map_mul_of_coprime hab, abs_mul]
    have ht : tau (a*b) = tau a * tau b := by
      simp [tau, hab.card_divisors_mul]
    rw [ht]
    exact mul_le_mul ha hb (abs_nonneg _) (Nat.cast_nonneg _)

/-- Equality of the divisor sums on any lower set implies equality on that set. -/
lemma cancel {L : ℕ} (hL : L ≠ 0) (f g : ℕ → ℝ)
    (he : ∀ d, d ∣ L → (∑ u ∈ d.divisors, f u) = ∑ u ∈ d.divisors, g u)
    (d : ℕ) (hd : d ∣ L) : f d = g d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have hd0 := ne_zero_of_dvd_ne_zero hL hd
    have hs := he d hd
    have hdd := Nat.mem_divisors.mpr ⟨dvd_refl d, hd0⟩
    rw [← sum_erase_add _ f hdd, ← sum_erase_add _ g hdd] at hs
    have hi : (∑ u ∈ d.divisors.erase d, f u) = ∑ u ∈ d.divisors.erase d, g u := by
      refine sum_congr rfl fun u hu => ?_
      obtain ⟨hne,hm⟩ := mem_erase.mp hu
      exact ih u (lt_of_le_of_ne (Nat.divisor_le hm) hne)
        ((Nat.mem_divisors.mp hm).1.trans hd)
    rw [hi] at hs
    exact add_left_cancel hs

theorem duality {L : ℕ} (hL : L ≠ 0) {p : ℕ → ℝ} (ht : Tail L p)
    (i : ℕ) (hi : i ∣ L) (j : ℕ) (hj : j ∣ L) :
    (∑ v ∈ L.divisors, p v * (pulse i v * psi j v)) = if j ∣ i then 1 else 0 := by
  refine cancel hL (fun u => ∑ v ∈ L.divisors, p v * (pulse i v * psi u v))
      (fun u => if u ∣ i then 1 else 0) ?_ j hj
  intro d hd
  rw [sum_comm]
  simp only [← mul_sum, recover_pulse]
  rw [moment hL ht i hi d hd, sum_boole]
  have hfilter : d.divisors.filter (· ∣ i) = (Nat.gcd i d).divisors := by
    ext n
    have hd0 := ne_zero_of_dvd_ne_zero hL hd
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hd0, Nat.gcd_ne_zero_right hd0, and_comm]
  rw [hfilter]
  rfl

theorem orthonormal {L : ℕ} (hL : L ≠ 0) {p : ℕ → ℝ} (ht : Tail L p)
    (i : ℕ) (hi : i ∣ L) (j : ℕ) (hj : j ∣ L) :
    (∑ v ∈ L.divisors, p v * (psi i v * psi j v)) = if i = j then 1 else 0 := by
  refine cancel hL (fun u => ∑ v ∈ L.divisors, p v * (psi u v * psi j v))
      (fun u => if u = j then 1 else 0) ?_ i hi
  intro d hd
  rw [sum_comm]
  simp only [← mul_sum, ← sum_mul, recover_pulse]
  have hd0 := ne_zero_of_dvd_ne_zero hL hd
  rw [duality hL ht d hd j hj]
  simp [sum_ite_eq', Nat.mem_divisors, hd0]

theorem coefficient {L : ℕ} (hL : L ≠ 0) {p : ℕ → ℝ} (ht : Tail L p)
    (c : ℕ → ℝ) (j : ℕ) (hj : j ∣ L) :
    (∑ v ∈ L.divisors, p v * ((∑ d ∈ v.divisors, c d) * psi j v)) =
      ∑ i ∈ L.divisors, if j ∣ i then c i / tau i else 0 := by
  calc
    _ = ∑ v ∈ L.divisors, ∑ i ∈ L.divisors,
        c i / tau i * (p v * (pulse i v * psi j v)) := by
      refine sum_congr rfl fun v hv => ?_
      rw [← raw_representation c v hv, sum_mul, mul_sum]
      refine sum_congr rfl fun _ _ => ?_
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_sum, duality hL ht i (Nat.mem_divisors.mp hi).1 j hj]
      split <;> simp

theorem maximal_coefficient {L : ℕ} (hL : L ≠ 0) {p : ℕ → ℝ} (ht : Tail L p)
    (c : ℕ → ℝ) (j : ℕ) (hj : j ∣ L)
    (hmax : ∀ i ∈ L.divisors, j ∣ i → i ≠ j → c i = 0) :
    (∑ v ∈ L.divisors, p v * ((∑ d ∈ v.divisors, c d) * psi j v)) = c j / tau j := by
  rw [coefficient hL ht c j hj, sum_eq_single_of_mem j (Nat.mem_divisors.mpr ⟨hj,hL⟩)]
  · simp
  · intro i hi hne
    by_cases h : j ∣ i
    · simp [hmax i hi h hne]
    · simp [h]

theorem l1_bound {L : ℕ} (hL : L ≠ 0) {p : ℕ → ℝ} (ht : Tail L p)
    (hp : ∀ v, 0 ≤ p v) (c : ℕ → ℝ) (j : ℕ) (hj : j ∣ L)
    (hmax : ∀ i ∈ L.divisors, j ∣ i → i ≠ j → c i = 0) :
    |c j| ≤ (tau j)^2 * ∑ v ∈ L.divisors, p v * |∑ d ∈ v.divisors, c d| := by
  have htau := tau_pos (ne_zero_of_dvd_ne_zero hL hj)
  have hh : |c j / tau j| ≤
      tau j * ∑ v ∈ L.divisors, p v * |∑ d ∈ v.divisors, c d| := by
    rw [← maximal_coefficient hL ht c j hj hmax, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    rw [abs_mul,abs_of_nonneg (hp v), abs_mul, ← mul_assoc, mul_comm (tau j)]
    exact mul_le_mul_of_nonneg_left (sup_bound j v) (mul_nonneg (hp v) (abs_nonneg _))
  rw [abs_div,abs_of_pos htau,div_le_iff₀ htau] at hh
  exact hh.trans_eq (by ring)

/-- Reconstruction formula for *every* real function on the grid. This gives
the spanning assertion directly, with no appeal to a dimension count. -/
theorem reconstruct {L : ℕ} (hL : L ≠ 0) {p : ℕ → ℝ} (ht : Tail L p)
    (w : ℕ → ℝ) (v : ℕ) (hv : v ∈ L.divisors) :
    w v = ∑ u ∈ L.divisors,
      (∑ t ∈ L.divisors, p t * (w t * psi u t)) * psi u v := by
  let g : ArithmeticFunction ℝ := ⟨fun d => if d = 0 then 0 else w d, by simp⟩
  let c : ArithmeticFunction ℝ := g * ArithmeticFunction.moebius
  have hw (t : ℕ) (h : t ∈ L.divisors) : (∑ i ∈ t.divisors, c i) = w t := by
    rw [← coe_mul_zeta_apply, show c = g * ArithmeticFunction.moebius from rfl, mul_assoc,
        coe_moebius_mul_coe_zeta, mul_one]
    exact ite_eq_right (Nat.pos_of_mem_divisors h).ne'
  calc
    _ = ∑ i ∈ L.divisors, c i / tau i * pulse i v :=
      (hw v hv).symm.trans (raw_representation c v hv).symm
    _ = ∑ i ∈ L.divisors, ∑ u ∈ L.divisors,
        (if u ∣ i then c i / tau i else 0) * psi u v := by
      refine sum_congr rfl fun i hi => ?_
      rw [← recover_pulse, ← Nat.divisors_filter_dvd_of_dvd hL
          (Nat.mem_divisors.mp hi).1, mul_sum, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u ∣ i <;> simp [hu]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun u hu => ?_
      rw [← sum_mul, ← coefficient hL ht c u (Nat.mem_divisors.mp hu).1]
      congr 1
      refine sum_congr rfl fun t h => ?_
      rw [hw t h]

/-- Weighted divisor-grid lemma with all objects quantified, including a
normalized law, orthonormal functions, exact reconstruction and both bounds. -/
theorem weighted_grid (L : ℕ) (hL : L ≠ 0) :
    ∃ p : ℕ → ℝ, (∀ v, 0 ≤ p v) ∧ (∑ v ∈ L.divisors, p v) = 1 ∧
      Tail L p ∧
      (∀ d v, (∑ u ∈ d.divisors, psi u v) = pulse d v) ∧
      (∀ d v, |psi d v| ≤ tau d) ∧
      (∀ i, i ∣ L → ∀ j, j ∣ L →
       (∑ v ∈ L.divisors, p v * (psi i v * psi j v)) = if i = j then 1 else 0) ∧
      (∀ (w : ℕ → ℝ), ∀ v ∈ L.divisors, w v = ∑ u ∈ L.divisors,
       (∑ t ∈ L.divisors, p t * (w t * psi u t)) * psi u v) ∧
      ∀ (c : ℕ → ℝ) (M : Finset ℕ), M ⊆ L.divisors →
        (∀ u ∈ M, ∀ i ∈ L.divisors, u ∣ i → i ≠ u → c i = 0) →
        ((∑ u ∈ M, (c u / tau u)^2) ≤
          ∑ v ∈ L.divisors, p v * (∑ d ∈ v.divisors, c d)^2) ∧
        ∀ j ∈ M, |c j| ≤ tau j ^ 2 * ∑ v ∈ L.divisors, p v * |∑ d ∈ v.divisors, c d| := by
  obtain ⟨p,hp,hs,ht⟩ := Observation.Law.exists_law L hL
  refine ⟨p,hp,hs,ht,recover_pulse,sup_bound,
    orthonormal hL (p := p) ht, reconstruct hL (p := p) ht, ?_⟩
  intro c M hM hmax
  exact ⟨divisor_energy hL (p := p) ht c M hM hmax, fun j hj =>
    l1_bound hL (p := p) ht hp c j (Nat.mem_divisors.mp (hM hj)).1 (hmax j hj)⟩

end
end Observation.Orthogonal
