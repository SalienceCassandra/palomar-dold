module

public import Observation.Law
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section


/-!
# The weighted grid and its energy inequality

The proof works with sums over finite grids.  In particular, the energy bound does
not require a choice of basis or any infinite-dimensional integration theorem.
A second proof of the coefficient formula below constructs the orthonormal
functions explicitly by Dirichlet convolution.
-/
namespace Observation.Gram
open Finset

noncomputable section
variable {ι ω : Type*}

/-- Quadratic form of a weighted Gram matrix. -/
theorem expand_energy (s : Finset ι) (Ω : Finset ω) (p : ω → ℝ)
    (X : ι → ω → ℝ) (a : ι → ℝ) :
    (∑ v ∈ Ω, p v * (∑ i ∈ s, a i * X i v)^2) =
    ∑ i ∈ s, ∑ j ∈ s, (a i * a j) * (∑ v ∈ Ω, p v * (X i v * X j v)) := by
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun v _ => ?_
  ring

/-- A finite Parseval identity for any incidence factorization of the second moment. -/
theorem gram_identity (s : Finset ι) (Ω : Finset ω) (p : ω → ℝ)
    (Z : ι → ι → ℝ) (a : ι → ℝ)
    (Y : ι → ω → ℝ)
    (hG : ∀ i ∈ s, ∀ j ∈ s, (∑ v ∈ Ω, p v * (Y i v * Y j v)) =
      ∑ u ∈ s, Z i u * Z j u) :
    (∑ v ∈ Ω, p v * (∑ i ∈ s, a i * Y i v)^2) =
    ∑ u ∈ s, (∑ i ∈ s, a i * Z i u)^2 := by
  have hz := expand_energy s s (fun _ => 1) Z a
  simp only [one_mul] at hz
  rw [expand_energy, hz]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [hG i hi j hj]

/-- The maximal active coefficients are isolated by incidence transposition.
The relation need only be reflexive on the selected indices. -/
theorem maximal_energy (s : Finset ι) (Ω : Finset ω) (p : ω → ℝ)
    (X : ι → ω → ℝ) (R : ι → ι → Prop) [DecidableRel R]
    (a : ι → ℝ) (M : Finset ι) (hM : M ⊆ s)
    (hrefl : ∀ u ∈ M, R u u)
    (hmax : ∀ u ∈ M, ∀ i ∈ s, R u i → i ≠ u → a i = 0)
    (hG : ∀ i ∈ s, ∀ j ∈ s, (∑ v ∈ Ω, p v * (X i v * X j v)) =
      ∑ u ∈ s, (if R u i then (1:ℝ) else 0) * (if R u j then (1:ℝ) else 0)) :
    (∑ u ∈ M, (a u)^2) ≤ ∑ v ∈ Ω, p v * (∑ i ∈ s, a i * X i v)^2 := by
  classical
  let Z : ι → ι → ℝ := fun i u => if R u i then 1 else 0
  rw [gram_identity s Ω p Z a X hG]
  refine le_trans (b := ∑ u ∈ M, (∑ i ∈ s, a i * Z i u)^2) ?_ ?_
  · refine le_of_eq (sum_congr rfl fun u hu => ?_)
    rw [sum_eq_single_of_mem u (hM hu)]
    · simp [Z, hrefl u hu]
    · intro i hi hne
      by_cases h : R u i
      · simp [hmax u hu i hi h hne]
      · simp [Z, h]
  · exact sum_le_sum_of_subset_of_nonneg hM fun _ _ _ => sq_nonneg _

theorem energy_bound (s : Finset ι) (Ω : Finset ω) (p : ω → ℝ)
    (X : ι → ω → ℝ) (R : ι → ι → Prop) [DecidableRel R]
    (a : ι → ℝ) (M : Finset ι) (hM : M ⊆ s)
    (hrefl : ∀ u ∈ M, R u u)
    (hmax : ∀ u ∈ M, ∀ i ∈ s, R u i → i ≠ u → a i = 0)
    (hG : ∀ i ∈ s, ∀ j ∈ s, (∑ v ∈ Ω, p v * (X i v * X j v)) =
      ∑ u ∈ s, (if R u i then (1:ℝ) else 0) * (if R u j then (1:ℝ) else 0))
    (hp : ∀ v ∈ Ω, 0 ≤ p v) (hprob : (∑ v ∈ Ω, p v) = 1)
    (D : ℝ) (hD : ∀ v ∈ Ω, |∑ i ∈ s, a i * X i v| ≤ D) :
    (∑ u ∈ M, (a u)^2) ≤ D^2 := by
  refine (maximal_energy s Ω p X R a M hM hrefl hmax hG).trans ?_
  calc
    _ ≤ ∑ v ∈ Ω, p v * D^2 := by
      refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hp v hv)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hD v hv) 2
    _ = D^2 := by rw [← sum_mul, hprob, one_mul]

open ArithmeticFunction
open scoped ArithmeticFunction

/-- Number of divisors, as a real weight. -/
def tau (i : ℕ) : ℝ := i.divisors.card

lemma tau_pos {i : ℕ} (hi : i ≠ 0) : 0 < tau i := by
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨i, Nat.mem_divisors.mpr ⟨dvd_refl _, hi⟩⟩)

lemma tau_product (i j : ℕ) :
    tau (Nat.lcm i j) * tau (Nat.gcd i j) = tau i * tau j := by
  have h : (Nat.lcm i j).divisors.card * (Nat.gcd i j).divisors.card =
      i.divisors.card * j.divisors.card := by
    simp only [← sigma_zero_apply]
    exact isMultiplicative_sigma.lcm_apply_mul_gcd_apply
  unfold tau
  exact_mod_cast h

/-- Normalized divisor pulse. -/
def pulse (i v : ℕ) : ℝ := if i ∣ v then tau i else 0

/-- Probability of each principal upper set in the divisibility order. -/
def Tail (L : ℕ) (p : ℕ → ℝ) : Prop :=
  ∀ d, d ∣ L → (∑ v ∈ L.divisors, if d ∣ v then p v else (0 : ℝ)) =
    1 / (d.divisors.card : ℝ)

theorem moment {L : ℕ} (hL : L ≠ 0) {p : ℕ → ℝ} (ht : Tail L p)
    (i : ℕ) (hi : i ∣ L) (j : ℕ) (hj : j ∣ L) :
    (∑ v ∈ L.divisors, p v * (pulse i v * pulse j v)) = tau (Nat.gcd i j) := by
  have h := Nat.lcm_dvd hi hj
  have htau := (tau_pos (ne_zero_of_dvd_ne_zero hL h)).ne'
  calc
    _ = (∑ v ∈ L.divisors, if Nat.lcm i j ∣ v then p v else 0) * (tau i * tau j) := by
      rw [sum_mul]
      refine sum_congr rfl fun v _ => ?_
      by_cases h1 : i ∣ v <;> by_cases h2 : j ∣ v <;>
        simp [pulse, Nat.lcm_dvd_iff, h1, h2]
    _ = tau (Nat.gcd i j) := by
      rw [ht _ h, ← tau_product]
      change (1 / tau (Nat.lcm i j)) * _ = _
      rw [← mul_assoc, div_mul_cancel₀ _ htau, one_mul]

theorem incidence {L : ℕ} (hL : L ≠ 0) (i : ℕ) (hi : i ∣ L) (j : ℕ) :
    tau (Nat.gcd i j) =
      ∑ u ∈ L.divisors, (if u ∣ i then (1:ℝ) else 0) *
                         (if u ∣ j then (1:ℝ) else 0) := by
  have hg : Nat.gcd i j ∣ L := (Nat.gcd_dvd_left i j).trans hi
  unfold tau
  rw [← Nat.divisors_filter_dvd_of_dvd hL hg, ← sum_boole]
  refine sum_congr rfl fun u _ => ?_
  by_cases h1 : u ∣ i <;> by_cases h2 : u ∣ j <;> simp [Nat.dvd_gcd_iff, h1, h2]

/-- Reparametrizing by normalized coefficients preserves the original reading. -/
theorem raw_representation {L : ℕ} (c : ℕ → ℝ) (v : ℕ) (hv : v ∈ L.divisors) :
    (∑ i ∈ L.divisors, c i / tau i * pulse i v) = ∑ d ∈ v.divisors, c d := by
  obtain ⟨hvl, hL⟩ := Nat.mem_divisors.mp hv
  rw [← Nat.divisors_filter_dvd_of_dvd hL hvl, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have hne := (tau_pos (Nat.pos_of_mem_divisors hi).ne').ne'
  by_cases h : i ∣ v <;> simp [pulse, h, div_mul_cancel₀ _ hne]

theorem divisor_energy {L : ℕ} (hL : L ≠ 0) {p : ℕ → ℝ} (ht : Tail L p)
    (c : ℕ → ℝ) (M : Finset ℕ) (hM : M ⊆ L.divisors)
    (hmax : ∀ u ∈ M, ∀ i ∈ L.divisors, u ∣ i → i ≠ u → c i = 0) :
    (∑ u ∈ M, (c u / tau u)^2) ≤
      ∑ v ∈ L.divisors, p v * (∑ d ∈ v.divisors, c d)^2 := by
  refine (maximal_energy L.divisors L.divisors p pulse (· ∣ ·)
    (fun i => c i / tau i) M hM (fun _ _ => dvd_refl _) ?_ ?_).trans_eq ?_
  · intro u hu i hi hui hne
    simp [hmax u hu i hi hui hne]
  · intro i hi j hj
    exact (moment hL ht i (Nat.mem_divisors.mp hi).1 j (Nat.mem_divisors.mp hj).1).trans
      (incidence hL i (Nat.mem_divisors.mp hi).1 j)
  · refine sum_congr rfl fun v hv => ?_
    rw [raw_representation c v hv]

theorem divisor_bound {L : ℕ} (hL : L ≠ 0) {p : ℕ → ℝ} (ht : Tail L p)
    (hp : ∀ v, 0 ≤ p v) (hprob : (∑ v ∈ L.divisors, p v) = 1)
    (c : ℕ → ℝ) (M : Finset ℕ) (hM : M ⊆ L.divisors)
    (hmax : ∀ u ∈ M, ∀ i ∈ L.divisors, u ∣ i → i ≠ u → c i = 0)
    (D : ℝ) (hD : ∀ v ∈ L.divisors, |∑ d ∈ v.divisors, c d| ≤ D) :
    (∑ u ∈ M, (c u / tau u)^2) ≤ D^2 := by
  refine (divisor_energy hL ht c M hM hmax).trans ?_
  calc
    _ ≤ ∑ v ∈ L.divisors, p v * D^2 := by
      refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hp v)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hD v hv) 2
    _ = D^2 := by rw [← sum_mul, hprob, one_mul]

theorem divisor_bound_unconditional {L : ℕ} (hL : L ≠ 0)
    (c : ℕ → ℝ) (M : Finset ℕ) (hM : M ⊆ L.divisors)
    (hmax : ∀ u ∈ M, ∀ i ∈ L.divisors, u ∣ i → i ≠ u → c i = 0)
    (D : ℝ) (hD : ∀ v ∈ L.divisors, |∑ d ∈ v.divisors, c d| ≤ D) :
    (∑ u ∈ M, (c u / tau u)^2) ≤ D^2 := by
  obtain ⟨p, hp, hs, ht⟩ := Observation.Law.exists_law L hL
  exact divisor_bound hL (p := p) ht hp hs c M hM hmax D hD

end
end Observation.Gram
