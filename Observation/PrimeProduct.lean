module

public import Mathlib.NumberTheory.Divisors

public section

/-- A prime divides a finite product of naturals exactly when it divides a factor. -/
theorem Nat.Prime.dividesProduct {p : ℕ} (hp : p.Prime)
    {S : Finset ℕ} (f : ℕ → ℕ) :
    p ∣ ∏ n ∈ S, f n ↔ ∃ n ∈ S, p ∣ f n := by
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s ha ih => simp [Finset.prod_insert ha, hp.dvd_mul, ih]
