module

public import Observation.Divisor
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Log

@[expose] public section


/-! # Prime supply for the signed lower construction in Section 8
The elementary central binomial coefficient argument. Only integer
inequalities are used, with no asymptotic assumption about the primes.
-/

namespace Observation.Chebyshev
open scoped BigOperators

def primesLE (n : ℕ) : Finset ℕ := (Finset.range (n+1)).filter Nat.Prime

theorem mem_primesLE {p n : ℕ} : p ∈ primesLE n ↔ p.Prime ∧ p ≤ n := by
  simp [primesLE, Nat.lt_succ_iff, and_comm]

theorem central_lower (n : ℕ) (hn : 0 < n) : 2^n ≤ n.centralBinom := by
  have h : 2*n ≤ 2^n := by
    cases n with
    | zero => omega
    | succ k =>
      rw [pow_succ', Nat.mul_comm 2 (k+1), Nat.mul_comm 2 (2^k)]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^n by exact pow_pos (by decide) _)
  calc
    (2:ℕ)^n * 2^n = 4^n := by rw [← mul_pow]; rfl
    _ ≤ 2*n * n.centralBinom := Nat.four_pow_le_two_mul_self_mul_centralBinom n hn
    _ ≤ 2^n * n.centralBinom := Nat.mul_le_mul_right _ h

theorem central_upper (n : ℕ) (hn : 0 < n) :
    n.centralBinom ≤ (2*n) ^ (primesLE (2*n)).card := by
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have hf : (∏ p ∈ primesLE (2*n), f p) = n.centralBinom := by
    unfold primesLE
    rw [Finset.prod_filter_of_ne]
    · exact n.prod_pow_factorization_centralBinom
    intro p _ h
    by_contra hnp
    apply h
    dsimp [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hnp, pow_zero]
  calc
    n.centralBinom = ∏ p ∈ primesLE (2*n), f p := hf.symm
    _ ≤ ∏ _p ∈ primesLE (2*n), 2*n := by
      apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro p _
      exact Nat.pow_factorization_choose_le (p := p) (k := n) (mul_pos (by decide) hn)
    _ = _ := Finset.prod_const _

theorem lower (n : ℕ) (hn : 0 < n) :
    n ≤ (primesLE (2*n)).card * (Nat.log 2 (2*n) + 1) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply ((central_lower n hn).trans (central_upper n hn)).trans
  rw [Nat.mul_comm (primesLE (2*n)).card, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le _


/-- Elementary, explicitly uniform bound on the rounding loss. -/
theorem log_subpower (k : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ d : ℕ, 0 < d → (Nat.log 2 d + 1)^k ≤ C * d := by
  refine ⟨(k+1)^k, pow_pos (Nat.succ_pos k) _, ?_⟩
  intro d hd
  have h := Divisor.prime_term k (Nat.log 2 d) 2 le_rfl
  refine h.trans (Nat.mul_le_mul ?_ (Nat.pow_log_le_self 2 hd.ne'))
  split_ifs
  · exact le_rfl
  · exact pow_pos (Nat.succ_pos k) _

/-- The lower bound on the supply of primes absorbs every fixed power
loss. This form keeps both sides integral even for small n. -/
theorem prime_subpower (k : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → n^k ≤ C * (primesLE (2*n)).card^(k+1) := by
  obtain ⟨C,hC,h⟩ := log_subpower (k+1)
  refine ⟨C*2, by omega, ?_⟩
  intro n hn
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    n^k*n = n^(k+1) := (pow_succ _ _).symm
    _ ≤ ((primesLE (2*n)).card * (Nat.log 2 (2*n) + 1))^(k+1) :=
      Nat.pow_le_pow_left (lower n hn) _
    _ ≤ (primesLE (2*n)).card^(k+1) * (C*(2*n)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (h (2*n) (by omega))
    _ = C*2 * (primesLE (2*n)).card^(k+1) * n := by ac_rfl

end Observation.Chebyshev
