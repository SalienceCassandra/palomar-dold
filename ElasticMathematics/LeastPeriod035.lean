module

public import ElasticMathematics.Edges035

@[expose] public section

namespace ElasticMathematics.LeastPeriod035
open Checkpoint035 Edges035

def PeriodForAll (D T : ℕ) : Prop :=
  ∀ w : ℕ→ℤ, Edges w → (∀ n, 0<n → |w n|≤(D:ℤ)) →
    ∀ n, 0<n → w (n+T)=w n

/-- Every divisor pulse through 2D forces divisibility of a universal period. -/
theorem forced_divisor (D T q : ℕ) (hq : 0<q) (hb : q≤2*D)
    (hT : PeriodForAll D T) : q∣T := by
  let a := delta 1 (-(q/2:ℕ):ℤ) + delta q 1
  let w := ghost a
  have hw (n : ℕ) (hn : 0<n) :
      w n = -(↑(q/2):ℤ) + if q∣n then (q:ℤ) else 0 := by
    dsimp [w,a]
    rw [ghost_add,ghost_delta _ _ _ hn,ghost_delta _ _ _ hn]
    simp
  have hb' (n : ℕ) (hn : 0<n) : |w n|≤(D:ℤ) := by
    rw [hw n hn,abs_le]
    split_ifs <;> omega
  have h := hT w (ghost_edges a) hb' q hq
  rw [hw _ (by omega),hw q hq,ite_eq_left (dvd_refl q)] at h
  have hdiv : q∣q+T := by
    by_contra hh
    rw [ite_eq_right hh] at h
    omega
  exact (Nat.dvd_add_iff_right (dvd_refl q)).mpr hdiv

/-- The lcm is the least positive universal period, and divides every other one. -/
theorem universal_iff (D T : ℕ) : PeriodForAll D T ↔ universalPeriod D ∣ T := by
  constructor
  · intro h
    unfold universalPeriod
    apply Finset.lcm_dvd
    intro q hq
    have hh := Finset.mem_Icc.mp hq
    exact forced_divisor D T q (by omega) hh.2 h
  · rintro ⟨k,rfl⟩ w hw hb n hn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,periodic D w hw hb _ (by omega),ih]

end ElasticMathematics.LeastPeriod035
