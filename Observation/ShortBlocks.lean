module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section


/-!
# Equal-width blocks and deterministic binary cuts

For each ordered pair of blocks, including a repeated block, take opposite
sides of a binary digit cut.  The same logarithmic list of cuts covers all
unordered pairs of distinct primes by allowing both orders of the blocks.
-/

namespace Observation.Short
open Finset

def block (U Y i : ℕ) : Finset ℕ :=
  (Icc 1 U).filter fun p => p.Prime ∧ Y < p ∧ p / Y = i

theorem block_cover {U Y p : ℕ} (hy : 0 < Y) (hp : p.Prime) (hpy : Y < p) (hpu : p ≤ U) :
    ∃ i ∈ Icc 1 U, p ∈ block U Y i :=
  ⟨p / Y,mem_Icc.mpr ⟨Nat.div_pos hpy.le hy,(Nat.div_le_self p Y).trans hpu⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hpu⟩,hp,hpy,rfl⟩⟩

theorem block_mem {U Y i p : ℕ} (hp : p ∈ block U Y i) :
    p.Prime ∧ Y < p ∧ p ≤ U ∧ i*Y ≤ p := by
  obtain ⟨hu,h,hy,rfl⟩ := mem_filter.mp hp
  exact ⟨h,hy,(mem_Icc.mp hu).2,Nat.div_mul_le_self p Y⟩

theorem block_card (U Y i : ℕ) (hy : 0 < Y) : (block U Y i).card ≤ Y := by
  have h : block U Y i ⊆ Ico (i*Y) ((i+1)*Y) := by
    intro p hp
    refine mem_Ico.mpr ⟨(block_mem hp).2.2.2,(Nat.div_lt_iff_lt_mul hy).mp ?_⟩
    rw [(mem_filter.mp hp).2.2.2]
    exact Nat.lt_succ_self _
  exact (card_le_card h).trans_eq (by rw [Nat.card_Ico,Nat.add_mul,one_mul,Nat.add_sub_cancel_left])

def left (U Y i bit : ℕ) : Finset ℕ :=
  (block U Y i).filter fun p => p.testBit bit = false

def right (U Y i bit : ℕ) : Finset ℕ :=
  (block U Y i).filter fun p => p.testBit bit = true

theorem left_subset (U Y i bit : ℕ) : left U Y i bit ⊆ block U Y i :=
  filter_subset _ _

theorem right_subset (U Y i bit : ℕ) : right U Y i bit ⊆ block U Y i :=
  filter_subset _ _

theorem cuts_disjoint (U Y i j bit : ℕ) : Disjoint (left U Y i bit) (right U Y j bit) := by
  rw [disjoint_left]
  intro p hp hq
  exact Bool.false_ne_true ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)

/-- A differing digit of two bounded natural numbers has index at most log₂ U. -/
theorem differing_bit {U p q : ℕ} (hp : p ≤ U) (hq : q ≤ U) (hne : p ≠ q) :
    ∃ bit ∈ range (Nat.log 2 U + 1), p.testBit bit ≠ q.testBit bit := by
  by_contra! h
  apply hne
  apply Nat.eq_of_testBit_eq
  intro bit
  by_cases hb : bit < Nat.log 2 U + 1
  · exact h bit (mem_range.mpr hb)
  have ht : U < 2^bit := Nat.lt_pow_of_log_lt (by decide) (by omega)
  exact (Nat.testBit_lt_two_pow (hp.trans_lt ht)).trans (Nat.testBit_lt_two_pow (hq.trans_lt ht)).symm

theorem cut_cover {U Y i j p q : ℕ} (hp : p ∈ block U Y i) (hq : q ∈ block U Y j) (hne : p ≠ q) :
    ∃ bit ∈ range (Nat.log 2 U + 1),
      (p ∈ left U Y i bit ∧ q ∈ right U Y j bit) ∨
      (q ∈ left U Y j bit ∧ p ∈ right U Y i bit) := by
  obtain ⟨bit,hbit,hneq⟩ := differing_bit (block_mem hp).2.2.1 (block_mem hq).2.2.1 hne
  refine ⟨bit,hbit,?_⟩
  cases h1 : p.testBit bit <;> cases h2 : q.testBit bit <;>
    simp_all [left,right]

end Observation.Short
