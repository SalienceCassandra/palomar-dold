module

public import Observation.ShortKit
public import Observation.ShortGrid
public import Observation.ShortComplete
public import Observation.ShortSizes
public import Observation.ShortTotal
public import Observation.SingleSupport

@[expose] public section


/-! Fixed tests for every pair of blocks and every individual block.
The hypotheses on earlier readings are logical implications inside the
guarantee, so all the tests are chosen before any answers arrive. -/
noncomputable section
namespace Observation.Short
open Finset Prefix Sparse
variable {D U Y i j bit : ℕ}

def NoMix (U Y : ℕ) (b : Coeff) : Prop :=
  ∀ p : ℕ, p.Prime → Y < p → p ≤ U → ∀ q : ℕ, q.Prime → Y < q → q ≤ U →
    p ≠ q → ∀ d : ℕ, p*q ∣ d → b d = 0

def One (D U Y i : ℕ) (b : Coeff) : Prop :=
  Signed id D b → (∀ v ∈ (Period.small U Y).divisors, word id b v = 0) →
    NoMix U Y b →
    ∀ d ∈ (Period.small U Y * (∏ p ∈ block U Y i,p)^2).divisors, b d = 0

def Two (D U Y bit i j : ℕ) (b : Coeff) : Prop :=
  Signed id D b → ∀ p ∈ left U Y i bit, ∀ q ∈ right U Y j bit,
    ∀ u : ℕ, u ∣ Period.small U Y → b (u*p*q) = 0

theorem one (hd : 0 < D) (hu : 0 < U) (hy : 0 < Y) (hi : i ∈ Icc 1 U) :
    Tests (U^(3*Y)) (price D * singleMass D Y i) (One D U Y i) := by
  let S := Period.small U Y
  let B := block U Y i
  have hS : S ≠ 0 := (Period.small_pos _ _).ne'
  have hB : ∀ p ∈ B, p.Prime ∧ S.Coprime p := by
    intro p hp
    obtain ⟨hpr,hpy,_⟩ := block_mem hp
    exact ⟨hpr,(Period.small_coprime U Y p hpr hpy).symm⟩
  have hL : S * (∏ p ∈ B,p)^2 ≠ 0 :=
    mul_ne_zero hS (pow_ne_zero _ (prod_ne_zero_iff.mpr fun p hp => (hB p hp).1.ne_zero))
  obtain ⟨f,hf,hz⟩ := grid_or_empty hd hL (pay hd (singleMass D Y i))
  apply (tests_grid (single_size (i:=i) hu hy) f hf).map
  intro b h hb h0 hm
  refine hz b hb (single_support (Nat.mul_pos (mem_Icc.mp hi).1 hy) hS hB
    (fun p hp => (block_mem hp).2.2.2) hb h0 ?_) h
  intro p hp q hq
  obtain ⟨hpr,hpy,hpu,_⟩ := block_mem hp
  obtain ⟨hqr,hqy,hqu,_⟩ := block_mem hq
  exact hm p hpr hpy hpu q hqr hqy hqu

theorem two (hd : 0 < D) (hu : 0 < U) (hy : 0 < Y) (bit : ℕ)
    (hi : i ∈ Icc 1 U) (hj : j ∈ Icc 1 U) :
    Tests (U^(3*Y)) (4*(price D*pairMass D Y i j)) (Two D U Y bit i j) := by
  let S := Period.small U Y
  let B := left U Y i bit
  let C := right U Y j bit
  let m := ∏ p ∈ B, p
  let n := ∏ p ∈ C, p
  have hb : ∀ p ∈ B, p.Prime ∧ i*Y ≤ p := by
    intro p hp
    obtain ⟨hpr,_,_,h⟩ := block_mem (left_subset U Y i bit hp)
    exact ⟨hpr,h⟩
  have hc : ∀ p ∈ C, p.Prime ∧ j*Y ≤ p := by
    intro p hp
    obtain ⟨hpr,_,_,h⟩ := block_mem (right_subset U Y j bit hp)
    exact ⟨hpr,h⟩
  have hL : S*m*n ≠ 0 := mul_ne_zero (mul_ne_zero (Period.small_pos U Y).ne'
    (prod_ne_zero_iff.mpr fun p hp => (hb p hp).1.ne_zero))
      (prod_ne_zero_iff.mpr fun p hp => (hc p hp).1.ne_zero)
  have hM : 0 < i*Y*(j*Y) :=
    Nat.mul_pos (Nat.mul_pos (mem_Icc.mp hi).1 hy) (Nat.mul_pos (mem_Icc.mp hj).1 hy)
  obtain ⟨f,hf,hz⟩ := cross_grid (A:=S*m) (B:=S*n) hd hL hM
    (Projection.pair_scale (S:=S) (cuts_disjoint U Y i j bit) hb hc)
    (pay hd (pairMass D Y i j))
  apply (four_grid (S*m) (S*n) (pair_size (i:=i) (j:=j) (bit:=bit) hu hy) f hf).map
  intro b h hs p hp q hq u hsu
  obtain ⟨hu',hl,hr⟩ := mixed_mem hsu hp hq
  exact hz b hs h _ hu' hl hr

theorem stages (hd : 0 < D) (hu : 0 < U) (hy : 0 < Y) (hc : U < Y^3) :
    Tests (U^(3*Y)) (total D Y U (price D)) (fun b =>
      b 0 = 0 → Signed id D b → (∀ d, 0 < d → b d ≠ 0 → d ≤ U) →
      (∀ v ∈ (Period.small U Y).divisors, word id b v = 0) →
      ∀ d, 0 < d → b d = 0) := by
  let I := Icc 1 U
  let J := range (Nat.log 2 U+1)
  let cost := fun i j => 4*(price D*pairMass D Y i j)
  have ha := combine I (fun i => price D*singleMass D Y i) (One D U Y)
    (fun _ hi => one hd hu hy hi)
  have hp := combine J (fun _ => ∑ i ∈ I, ∑ j ∈ I, cost i j)
    (fun t b => ∀ i ∈ I, ∀ j ∈ I, Two D U Y t i j b)
    (fun t _ => combine I (fun i => ∑ j ∈ I, cost i j)
      (fun i b => ∀ j ∈ I, Two D U Y t i j b)
      (fun i hi => combine I (cost i) (Two D U Y t i) (fun _ hj => two hd hu hy t hi hj)))
  apply (ha.join hp).map
  intro b h hz hs hb h0
  have hn : NoMix U Y b := by
    intro p hpr hpy hpu q hqr hqy hqu hne d hdiv
    by_cases hbd : b d = 0
    · exact hbd
    have hd' : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hbd hz)
    obtain ⟨u,hsu,rfl⟩ := mixed_peel hc hpy hqy hd' (hb d hd' hbd) hdiv
    obtain ⟨i,hi,hpi⟩ := block_cover hy hpr hpy hpu
    obtain ⟨j,hj,hqj⟩ := block_cover hy hqr hqy hqu
    obtain ⟨t,ht,hc'⟩ := cut_cover hpi hqj hne
    rcases hc' with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact h.2 t ht i hi j hj hs p hl q hr u hsu
    · rw [mul_right_comm]
      exact h.2 t ht j hj i hi hs q hl p hr u hsu
  exact complete hc hy hb h0 (fun p hp hy hu q hq hy' hu' hne d _ =>
    hn p hp hy hu q hq hy' hu' hne d) (fun i hi => h.1 i hi hs h0 hn)

end Observation.Short
