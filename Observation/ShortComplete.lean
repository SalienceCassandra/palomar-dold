module

public import Observation.ShortFactors
public import Observation.ShortBlocks
public import Observation.Prefix

@[expose] public section


/-! # Exhaustion of the coefficient support by the three grid families -/
namespace Observation.Short
open Finset

theorem complete {U Y : ℕ} {b : ℕ → ℤ} (hc : U < Y^3) (hy : 0 < Y)
    (hb : ∀ d, 0 < d → b d ≠ 0 → d ≤ U)
    (h0 : ∀ v ∈ (Period.small U Y).divisors, Prefix.word id b v = 0)
    (hm : ∀ p : ℕ, p.Prime → Y < p → p ≤ U →
      ∀ q : ℕ, q.Prime → Y < q → q ≤ U → p ≠ q →
      ∀ d : ℕ, 0 < d → p*q ∣ d → b d = 0)
    (hs : ∀ i ∈ Icc 1 U, ∀ d ∈ (Period.small U Y * (∏ p ∈ block U Y i, p)^2).divisors,
      b d = 0) : ∀ d, 0 < d → b d = 0 := by
  intro d hd
  by_cases hn : b d = 0
  · exact hn
  rcases factors hc hd (hb d hd hn) with h|⟨p,u,hp,hpy,hpu,hu,hd'⟩|
    ⟨p,q,u,hp,hpy,hpu,hq,hqy,hqu,hpq,_,hd'⟩
  · have he : (d : ℤ) * b d = 0 := by
      refine (Prefix.inversion id b d hd).trans ?_
      refine sum_eq_zero fun e he => ?_
      rw [h0 e (Nat.mem_divisors.mpr
        ⟨(Nat.mem_divisors.mp he).1.trans h,(Period.small_pos _ _).ne'⟩),mul_zero]
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hd.ne')
  · obtain ⟨i,hi,hpi⟩ := block_cover hy hp hpy hpu
    apply hs i hi d
    have hm' := Finset.dvd_prod_of_mem (fun z : ℕ => z) hpi
    apply Nat.mem_divisors.mpr
    refine ⟨?_,mul_ne_zero (Period.small_pos _ _).ne'
      (pow_ne_zero 2 (prod_ne_zero_iff.mpr (fun p h => (block_mem h).1.ne_zero)))⟩
    rcases hd' with h|h <;> rw [h]
    · exact mul_dvd_mul hu (hm'.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
    · exact mul_dvd_mul hu (pow_dvd_pow_of_dvd hm' _)
  · refine hm p hp hpy hpu q hq hqy hqu hpq d hd ?_
    rw [hd',mul_assoc]
    exact dvd_mul_left _ _

theorem mixed_peel {U Y d p q : ℕ} (hc : U < Y^3) (hp : Y < p) (hq : Y < q)
    (hd : 0 < d) (hu : d ≤ U) (hdv : p*q ∣ d) :
    ∃ u : ℕ, u ∣ Period.small U Y ∧ d = u*p*q := by
  obtain ⟨u,rfl⟩ := hdv
  have hul : u ∣ p*q*u := dvd_mul_left _ _
  have hup := Nat.pos_of_dvd_of_pos hul hd
  refine ⟨u,Period.small_cover hup ((Nat.le_of_dvd hd hul).trans hu) ?_, ?_⟩
  · intro r _ hr
    by_contra! h
    have hl := h.le.trans (Nat.le_of_dvd hup hr)
    have h3 : Y^3 ≤ p*q*u := by
      rw [pow_succ,sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul hp.le hq.le) hl
    exact (not_le.mpr hc) (h3.trans hu)
  · rw [mul_assoc u, mul_comm u]

end Observation.Short
