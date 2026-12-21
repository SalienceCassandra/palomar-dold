module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section


/-!
# An explicit subpower bound for the divisor count (Section 6)

For each k, split primes at 2^k. Dividing an exponent by k+1 gives a
uniform elementary bound at all small primes, avoiding any analytic limits.
-/

namespace Observation.Divisor
open scoped BigOperators

theorem prime_term (k e p : ℕ) (hp : 2 ≤ p) :
    (e + 1)^k ≤ (if p < 2^k then (k+1)^k else 1) * p^e := by
  split_ifs with h
  · have hdiv : e + 1 ≤ (k+1) * (e/(k+1) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have h1 := Nat.div_add_mod e (k+1)
      have h2 : e % (k+1) < k+1 := Nat.mod_lt e (Nat.succ_pos k)
      omega
    have hpow : (e/(k+1)) * k ≤ e :=
      (Nat.mul_le_mul_left _ (Nat.le_succ k)).trans (Nat.div_mul_le_self _ _)
    calc
      _ ≤ ((k+1) * 2^(e/(k+1)))^k :=
        Nat.pow_le_pow_left (hdiv.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)) _
      _ = (k+1)^k * 2^((e/(k+1))*k) := by rw [mul_pow, Nat.pow_mul]
      _ ≤ (k+1)^k * p^e := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right (by decide : 0 < 2) hpow).trans (Nat.pow_le_pow_left hp e))
  · calc
      _ ≤ (2^e)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = (2^k)^e := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm e]
      _ ≤ 1 * p^e := by rw [one_mul]; exact Nat.pow_le_pow_left (le_of_not_gt h) _

theorem explicit_subpower (k d : ℕ) (hd : 0 < d) :
    d.divisors.card ^ k ≤ ((k+1)^k)^(2^k) * d := by
  have hprod : (∏ p ∈ d.primeFactors, p ^ d.factorization p) = d :=
    Nat.prod_factorization_pow_eq_self hd.ne'
  have hcount : (d.primeFactors.filter (fun p => p < 2^k)).card ≤ 2^k := by
    have hs : (d.primeFactors.filter (fun p => p < 2^k)) ⊆ Finset.range (2^k) :=
      fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hs).trans_eq (Finset.card_range _)
  rw [Nat.card_divisors hd.ne', ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ d.primeFactors,
        (if p < 2^k then (k+1)^k else 1) * p^(d.factorization p) := by
      apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      exact fun p hp => prime_term k _ p (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, hprod, ← Finset.prod_filter, Finset.prod_const]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (pow_pos (Nat.succ_pos k) k) hcount)

theorem subpower (k : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ d : ℕ, 0 < d → d.divisors.card ^ k ≤ C * d :=
  ⟨((k+1)^k)^(2^k), pow_pos (pow_pos (Nat.succ_pos k) k) _, explicit_subpower k⟩

theorem active_subpower (k : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ D d : ℕ, 0 < d → d ≤ D * d.divisors.card →
      d.divisors.card ^ k ≤ C * D := by
  obtain ⟨C,hC,h⟩ := subpower (k+1)
  refine ⟨C,hC,?_⟩
  intro D d hd hD
  have hpos : 0 < d.divisors.card :=
    Finset.card_pos.mpr ⟨d,Nat.mem_divisors.mpr ⟨dvd_rfl,hd.ne'⟩⟩
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [← pow_succ, Nat.mul_assoc]
  exact (h d hd).trans (Nat.mul_le_mul_left _ hD)

end Observation.Divisor
