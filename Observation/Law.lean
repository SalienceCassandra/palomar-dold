module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Positivity.Basic

@[expose] public section


/-! A finite probability law on the divisors of L. The coprime-product step
constructs the joint law as the image of a product of marginal laws. -/

namespace Observation.Law

open Finset

/-- The required upper-tail conditions. Normalization follows by taking d = 1. -/
def Tails (L : ℕ) (p : ℕ → ℝ) : Prop :=
  (∀ v, 0 ≤ p v) ∧ ∀ d : ℕ, d ∣ L →
      (∑ v ∈ L.divisors, if d ∣ v then p v else (0 : ℝ)) = 1 / (d.divisors.card : ℝ)

/-- Push forward the weights of an auxiliary finite space into the divisor grid. -/
private theorem push {ι : Type} (s : Finset ι) (v : ι → ℕ) (w : ι → ℝ)
    {L : ℕ} (hv : ∀ i ∈ s, v i ∈ L.divisors) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : ∀ d : ℕ, d ∣ L →
      (∑ i ∈ s, if d ∣ v i then w i else 0) = 1 / (d.divisors.card : ℝ)) :
    ∃ p, Tails L p := by
  refine ⟨fun k => ∑ i ∈ s, if v i = k then w i else 0, ?_, ?_⟩
  · intro k
    exact sum_nonneg fun i hi => ite_nonneg (hw i hi) le_rfl
  · intro d hd
    rw [← ht d hd, ← sum_filter, sum_comm]
    refine sum_congr rfl ?_
    intro i hi
    rw [sum_ite_eq _ (v i) (fun _ => w i)]
    simp only [mem_filter, hv i hi, true_and]

/-- The survival function on one truncated prime-power chain. -/
noncomputable def tail (n i : ℕ) : ℝ := if i ≤ n then 1 / ((i : ℝ) + 1) else 0

theorem tail_monotone_step (n i : ℕ) : tail n (i + 1) ≤ tail n i := by
  unfold tail
  by_cases h : i + 1 ≤ n
  · rw [ite_eq_left h, ite_eq_left (by omega : i ≤ n), Nat.cast_add, Nat.cast_one]
    exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right zero_le_one)
  · rw [ite_eq_right h]
    split
    · positivity
    · exact le_rfl

/-- Differencing the tails and summing again gives the requested probability. -/
theorem tail_sum (n k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ range (n+1), if k ≤ i then tail n i - tail n (i+1) else 0)
      = 1 / ((k : ℝ) + 1) := by
  calc
    _ = ∑ i ∈ range (n+1), (tail n (max i k) - tail n (max (i+1) k)) := by
        refine sum_congr rfl ?_
        intro i _
        by_cases hi : k ≤ i
        · rw [ite_eq_left hi, max_eq_left hi, max_eq_left (by omega : k ≤ i + 1)]
        · rw [ite_eq_right hi, max_eq_right (by omega : i ≤ k),
            max_eq_right (by omega : i+1 ≤ k), sub_self]
    _ = _ := by
      rw [sum_range_sub' (fun i => tail n (max i k))]
      simp [tail, hk, max_eq_left (by omega : k ≤ n+1)]

private theorem primeLaw {p : ℕ} (hp : p.Prime) (n : ℕ) : ∃ q, Tails (p^n) q := by
  refine push (range (n+1)) (fun i => p^i) (fun i => tail n i - tail n (i+1)) ?_ ?_ ?_
  · intro i hi
    exact (Nat.mem_divisors_prime_pow hp n).mpr ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), rfl⟩
  · exact fun i _ => sub_nonneg.mpr (tail_monotone_step n i)
  · intro d hd
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    simp only [Nat.pow_dvd_pow_iff_le_right hp.one_lt, tail_sum n k hk, Nat.divisors_prime_pow hp,
      card_map, card_range, Nat.cast_add, Nat.cast_one]

/-- Divisibility splits over a pair of coprime factors. -/
theorem split_dvd {m n a b u v : ℕ} (h : m.Coprime n)
    (ha : a ∣ m) (hb : b ∣ n) (hu : u ∣ m) (hv : v ∣ n) :
    a*b ∣ u*v ↔ a ∣ u ∧ b ∣ v := by
  constructor
  · intro hc
    exact ⟨(h.of_dvd ha hv).dvd_mul_right.mp ((dvd_mul_right a b).trans hc),
      (h.symm.of_dvd hb hu).dvd_mul_left.mp ((dvd_mul_left b a).trans hc)⟩
  · rintro ⟨h1,h2⟩
    exact Nat.mul_dvd_mul h1 h2

private theorem productLaw {m n : ℕ} (h : m.Coprime n) {p q : ℕ → ℝ}
    (hp : Tails m p) (hq : Tails n q) : ∃ r, Tails (m*n) r := by
  refine push (m.divisors ×ˢ n.divisors) (fun t => t.1*t.2)
    (fun t => p t.1 * q t.2) ?_ ?_ ?_
  · rintro ⟨u,v⟩ ht
    obtain ⟨hu,hv⟩ := mem_product.mp ht
    obtain ⟨hu',hm⟩ := Nat.mem_divisors.mp hu
    obtain ⟨hv',hn⟩ := Nat.mem_divisors.mp hv
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul hu' hv', mul_ne_zero hm hn⟩
  · exact fun t _ => mul_nonneg (hp.1 t.1) (hq.1 t.2)
  · intro d hd
    obtain ⟨a,b,ha,hb,rfl⟩ : ∃ a b, a ∣ m ∧ b ∣ n ∧ d = a*b :=
      ⟨d.gcd m, d.gcd n, Nat.gcd_dvd_right _ _, Nat.gcd_dvd_right _ _,
        ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime h).mpr hd).symm⟩
    rw [sum_product, (h.of_dvd ha hb).card_divisors_mul, Nat.cast_mul, ← one_div_mul_one_div,
      ← hp.2 a ha, ← hq.2 b hb, sum_mul]
    refine sum_congr rfl ?_
    intro u hu
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro v hv
    have hiff := split_dvd h ha hb (Nat.mem_divisors.mp hu).1 (Nat.mem_divisors.mp hv).1
    by_cases h1 : a ∣ u <;> by_cases h2 : b ∣ v <;> simp [hiff, h1, h2]

private theorem lawAux (L : ℕ) : L ≠ 0 → ∃ p, Tails L p := by
  refine Nat.recOnPrimeCoprime (motive := fun l => l ≠ 0 → ∃ p, Tails l p) ?_ ?_ ?_ L
  · exact fun h => False.elim (h rfl)
  · exact fun _ n hp _ => primeLaw hp n
  · intro a b ha hb h ih jh _
    obtain ⟨p,hp⟩ := ih (by omega)
    obtain ⟨q,hq⟩ := jh (by omega)
    exact productLaw h hp hq

/-- A normalized nonnegative law whose upper tail at d is 1 divided by
the number of divisors of d, simultaneously at every divisor of L. -/
theorem exists_law (L : ℕ) (hL : L ≠ 0) :
    ∃ p : ℕ → ℝ, (∀ v, 0 ≤ p v) ∧ (∑ v ∈ L.divisors, p v) = 1 ∧
      ∀ d : ℕ, d ∣ L →
        (∑ v ∈ L.divisors, if d ∣ v then p v else (0 : ℝ)) = 1 / (d.divisors.card : ℝ) := by
  obtain ⟨p, hp, ht⟩ := lawAux L hL
  refine ⟨p, hp, ?_, ht⟩
  simpa using ht 1 (one_dvd L)

end Observation.Law
