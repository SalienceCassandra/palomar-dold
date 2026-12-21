module

public import Observation.Period

@[expose] public section


/-! Divisor-grid cover for a cube-root threshold. -/
namespace Observation.Short
open Finset Chebyshev

theorem small_upper {U : ℕ} (Y : ℕ) (hu : 0 < U) : Period.small U Y ≤ U^Y := by
  have hc : (primesLE Y).card ≤ Y := by
    have hs : primesLE Y ⊆ Icc 1 Y := fun p hp =>
      mem_Icc.mpr ⟨(mem_primesLE.mp hp).1.pos, (mem_primesLE.mp hp).2⟩
    simpa using card_le_card hs
  apply le_trans _ (Nat.pow_le_pow_right hu hc)
  rw [Period.small,← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p _ => Nat.pow_log_le_self p hu.ne')

private theorem peel {U Y d : ℕ} (hd : 0 < d) (hu : d ≤ U)
    (hs : ¬d ∣ Period.small U Y) :
    ∃ p n : ℕ, p.Prime ∧ Y < p ∧ p ≤ U ∧ 0 < n ∧ n ≤ U ∧ d = n*p := by
  have h : ¬(∀ p, Nat.Prime p → p ∣ d → p ≤ Y) := fun h => hs (Period.small_cover hd hu h)
  push_neg at h
  obtain ⟨p,hp,hpd,hy⟩ := h
  have hpU := (Nat.le_of_dvd hd hpd).trans hu
  obtain ⟨n,rfl⟩ := hpd
  exact ⟨p,n,hp,hy,hpU,Nat.pos_of_dvd_of_pos (dvd_mul_left n _) hd,
    (Nat.le_of_dvd hd (dvd_mul_left n _)).trans hu,mul_comm p n⟩

/-- An eligible index has at most two large prime factors, with multiplicity. -/
theorem factors {U Y d : ℕ} (hc : U < Y^3) (hd : 0 < d) (hu : d ≤ U) :
    d ∣ Period.small U Y ∨
    (∃ p u : ℕ, p.Prime ∧ Y < p ∧ p ≤ U ∧ u ∣ Period.small U Y ∧
      (d = u*p ∨ d = u*p^2)) ∨
    (∃ p q u : ℕ, p.Prime ∧ Y < p ∧ p ≤ U ∧ q.Prime ∧ Y < q ∧ q ≤ U ∧ p ≠ q ∧
      u ∣ Period.small U Y ∧ d = u*p*q) := by
  by_cases hs : d ∣ Period.small U Y
  · exact Or.inl hs
  right
  obtain ⟨q,n,hq,hqy,hqu,hn,hnU,hdn⟩ := peel hd hu hs
  by_cases hns : n ∣ Period.small U Y
  · exact Or.inl ⟨q,n,hq,hqy,hqu,hns,Or.inl hdn⟩
  obtain ⟨p,u,hp,hpy,hpu,hu',huU,hnu⟩ := peel hn hnU hns
  have hsmall : u ∣ Period.small U Y := by
    apply Period.small_cover hu' huU
    intro r _ hru
    by_contra! hyr
    have hyl := hyr.le.trans (Nat.le_of_dvd hu' hru)
    have hh : Y^3 ≤ d := by
      rw [hdn,hnu,pow_succ,sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul hyl hpy.le) hqy.le
    exact (not_le.mpr hc) (hh.trans hu)
  rw [hdn,hnu]
  by_cases hpq : p=q
  · subst q
    exact Or.inl ⟨p,u,hp,hpy,hpu,hsmall,Or.inr (by rw [sq,mul_assoc])⟩
  exact Or.inr ⟨p,q,u,hp,hpy,hpu,hq,hqy,hqu,hpq,hsmall,rfl⟩

end Observation.Short
