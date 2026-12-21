module

public import ElasticMathematics.Fourier035

@[expose] public section


/-! Sharp cost threshold for an entire cyclic period. -/
namespace ElasticMathematics.Threshold035
open scoped BigOperators
open ElasticMathematics.Fourier035 ElasticMathematics.Mixed035
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cost (B : ℤ) (z : ι→ℤ) : ℕ := (support z).card + (large B z).card

omit [DecidableEq ι] in
theorem abs_le_cost (B : ℤ) (hB : 0≤B) (z : ι→ℤ)
    (hb : ∀ i, |z i|≤2*B) :
    (∑ i, |z i|) ≤ B * (cost B z : ℤ) := by
  classical
  have h1 : ∀ i, |z i|≤B*((if z i≠0 then 1 else 0)+(if B < |z i| then 1 else 0)) := by
    intro i
    have hi := hb i
    by_cases hz : z i=0
    · simp [hz,not_lt_of_ge hB]
    · by_cases hlarge : B < |z i|
      · simp [hz,hlarge]; linarith
      · simp [hz,hlarge]; omega
  have he := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => h1 i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at he
  unfold cost support large
  push_cast
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_filter,Finset.sum_filter]
  exact he

variable (L : ℕ) [NeZero L]

theorem period_cost_lower (B : ℤ) (hB : 0≤B) (a : ℕ→ℤ)
    (hn : periodicGhost L a ≠ 0) (hb : ∀ i, |periodicGhost L a i|≤2*B) :
    (L:ℤ) ≤ B*(cost B (periodicGhost L a):ℤ) :=
  (complete_period_l1 L a hn).trans (abs_le_cost B hB _ hb)

/-- A pulse of divisor B realizes the lower bound whenever B divides the period. -/
theorem pulse_value (B : ℕ) (hB : B∣L) (x : ZMod L) :
    periodicGhost L (Checkpoint035.delta B 1) x = if B∣x.val then (B:ℤ) else 0 := by
  classical
  unfold periodicGhost Checkpoint035.delta
  have hmem : B∈L.divisors := Nat.mem_divisors.mpr ⟨hB,NeZero.ne L⟩
  rw [Finset.sum_eq_single B]
  · simp
  · intro d hd hne
    simp [hne]
  · intro h
    contradiction

theorem pulse_cost (B : ℕ) (hp : 0<B) (hB : B∣L) :
    cost (B:ℤ) (periodicGhost L (Checkpoint035.delta B 1)) = L/B := by
  classical
  have hl : large (B:ℤ) (periodicGhost L (Checkpoint035.delta B 1)) = ∅ := by
    ext x
    simp only [mem_large,Finset.notMem_empty,iff_false]
    rw [pulse_value L B hB]
    split_ifs <;> simp
  have hs : support (periodicGhost L (Checkpoint035.delta B 1)) =
      Finset.univ.filter (fun x : ZMod L => x ∈ divisorSubgroup L B hB) := by
    ext x
    simp only [mem_support,Finset.mem_filter,Finset.mem_univ,true_and,mem_divisorSubgroup]
    rw [pulse_value L B hB]
    split_ifs <;> simp_all [hp.ne']
  rw [cost,hl,Finset.card_empty,add_zero,hs]
  let : Fintype (divisorSubgroup L B hB) := Fintype.ofFinite _
  have hc := (divisorSubgroup L B hB).index_mul_card
  rw [divisorSubgroup_index,Nat.card_eq_fintype_card,Nat.card_zmod] at hc
  rw [← Fintype.card_subtype]
  exact (Nat.mul_div_cancel_left _ hp).symm.trans (congrArg (fun z : ℕ => z/B) hc)

theorem pulse_nonzero (B : ℕ) (hp : 0<B) (hB : B∣L) :
    periodicGhost L (Checkpoint035.delta B 1) ≠ 0 := by
  intro hh
  have he := congrFun hh 0
  rw [pulse_value L B hB,ZMod.val_zero,ite_eq_left (dvd_zero B)] at he
  simp [hp.ne'] at he

theorem pulse_bounded (B : ℕ) (hB : B∣L) (x : ZMod L) :
    |periodicGhost L (Checkpoint035.delta B 1) x|≤2*(B:ℤ) := by
  rw [pulse_value L B hB]
  split_ifs <;> simp
  omega

/-- Full-period minimum mixed cost, including a witness attaining the bound.
Expressed without a noncomputable minimization, so no attainment hypothesis is hidden. -/
theorem sharp_complete_period (B : ℕ) (hp : 0<B) (hB : B∣L) :
    (∀ a : ℕ→ℤ, periodicGhost L a ≠ 0 →
      (∀ x, |periodicGhost L a x|≤2*(B:ℤ)) →
      L/B ≤ cost (B:ℤ) (periodicGhost L a)) ∧
    ∃ a : ℕ→ℤ, periodicGhost L a ≠ 0 ∧
      (∀ x, |periodicGhost L a x|≤2*(B:ℤ)) ∧
      cost (B:ℤ) (periodicGhost L a) = L/B := by
  refine ⟨?_, ⟨Checkpoint035.delta B 1, pulse_nonzero L B hp hB,
    pulse_bounded L B hB,pulse_cost L B hp hB⟩⟩
  intro a hn ha
  have h := period_cost_lower L (B:ℤ) (by omega) a hn ha
  have hnat : L ≤ B * cost (B:ℤ) (periodicGhost L a) := by exact_mod_cast h
  exact Nat.div_le_of_le_mul (by simpa [mul_comm] using hnat)

/-- Exact injection threshold for any additive observation whose invisible vectors
are the periodic ghost lattice. The hypothesis is an explicit kernel identity. -/
theorem sharp_collision {A : Type*} [AddCommGroup A]
    (O : (ZMod L→ℤ) →+ A) (B t : ℕ) (hp : 0<B) (hB : B∣L)
    (hk : ∀ z, O z=0 ↔ ∃ a, z=periodicGhost L a) :
    (∃ e f : ZMod L→ℤ, Admissible t (B:ℤ) e ∧ Admissible t (B:ℤ) f ∧
      e≠f ∧ O e=O f) ↔ L/B ≤ 2*t := by
  rw [collision_iff O t (B:ℤ) (by omega)]
  constructor
  · rintro ⟨z,hn,ho,hz⟩
    obtain ⟨a,rfl⟩ := (hk z).mp ho
    have hcost : L/B ≤ cost (B:ℤ) (periodicGhost L a) :=
      (sharp_complete_period L B hp hB).1 a hn hz.2
    exact hcost.trans hz.1
  · intro h
    obtain ⟨a,hn,hb,hc⟩ := (sharp_complete_period L B hp hB).2
    refine ⟨periodicGhost L a,hn,(hk _).mpr ⟨a,rfl⟩,?_,hb⟩
    change cost (B:ℤ) (periodicGhost L a) ≤ 2*t
    rwa [hc]

end ElasticMathematics.Threshold035
