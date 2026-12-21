module

public import ElasticMathematics.Edges035
public import ElasticMathematics.Mixed035
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.QuotientGroup

@[expose] public section


/-! Complete-period L1 bound by integral finite Fourier coefficients.
The proof works for all integral combinations of cyclic subgroup indicators
weighted by their index, i.e. cyclic virtual permutation characters. -/
namespace ElasticMathematics.Fourier035
open scoped BigOperators
open ZMod AddChar Classical
variable (L : ℕ) [NeZero L]

noncomputable def transform (f : ZMod L → ℤ) (k : ZMod L) : ℂ :=
  ∑ x : ZMod L, (f x : ℂ) * stdAddChar (x*k)

theorem transform_nonzero (f : ZMod L → ℤ) (hf : f ≠ 0) :
    ∃ k, transform L f k ≠ 0 := by
  classical
  by_contra! h
  apply hf
  funext j
  have hsum : (∑ k : ZMod L, transform L f k * stdAddChar (-(j*k))) = 0 := by
    simp [h]
  unfold transform at hsum
  simp only [Finset.sum_mul, mul_assoc, ← map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul] at hsum
  rw [Finset.sum_comm] at hsum
  simp only [← Finset.mul_sum] at hsum
  have ht (x : ZMod L) : (∑ k : ZMod L, stdAddChar ((x-j)*k)) =
      if x=j then (L:ℂ) else 0 := by
    simp_rw [mul_comm (x-j)]
    rw [AddChar.sum_mulShift (x-j) (ZMod.isPrimitive_stdAddChar L)]
    simp [sub_eq_zero, ZMod.card]
  simp only [ht, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  have hL : (L:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  exact_mod_cast (mul_eq_zero.mp hsum).resolve_right hL

noncomputable def restricted (H : AddSubgroup (ZMod L)) (k : ZMod L) :
    AddChar H ℂ :=
  (stdAddChar.mulShift k).compAddMonoidHom H.subtype

theorem index_sum (H : AddSubgroup (ZMod L)) (k : ZMod L) :
    (∑ x : ZMod L, if x∈H then (H.index : ℂ) * stdAddChar (x*k) else 0) =
      if restricted L H k = 1 then (L:ℂ) else 0 := by
  classical
  let : Fintype H := Fintype.ofFinite H
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  rw [← Finset.mul_sum]
  have he : (∑ x : H, stdAddChar ((x:ZMod L)*k)) = ∑ x : H, restricted L H k x := by
    apply Finset.sum_congr rfl
    intro x _
    simp [restricted, mul_comm]
  rw [Finset.subtype_univ, he]
  split_ifs with h
  · rw [AddChar.sum_eq_card_of_eq_one h]
    have hc := H.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card] at hc
    exact_mod_cast hc
  · rw [AddChar.sum_eq_zero_of_ne_one h, mul_zero]

noncomputable def virtualChar {ι : Type*} [Fintype ι]
    (H : ι → AddSubgroup (ZMod L)) (a : ι → ℤ) (x : ZMod L) : ℤ :=
  ∑ i, if x∈H i then ((H i).index : ℤ) * a i else 0

theorem transform_integral {ι : Type*} [Fintype ι]
    (H : ι → AddSubgroup (ZMod L)) (a : ι → ℤ) (k : ZMod L) :
    ∃ b : ℤ, transform L (virtualChar L H a) k = (L:ℂ) * (b:ℂ) := by
  classical
  refine ⟨∑ i, if restricted L (H i) k = 1 then a i else 0, ?_⟩
  unfold transform virtualChar
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (∑ x : ZMod L,
      (if x∈H i then ((H i).index : ℂ) * (a i:ℂ) else 0) * stdAddChar (x*k)) =
      (a i:ℂ) * ∑ x : ZMod L, if x∈H i then ((H i).index:ℂ)*stdAddChar (x*k) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> ring
  rw [he, index_sum L]
  split_ifs <;> ring

theorem transform_bound (f : ZMod L → ℤ) (k : ZMod L) :
    ‖transform L f k‖ ≤ ∑ x : ZMod L, (|f x| : ℤ) := by
  unfold transform
  calc
    _ ≤ ∑ x : ZMod L, ‖(f x:ℂ)*stdAddChar (x*k)‖ := norm_sum_le _ _
    _ = _ := by
      push_cast
      apply Finset.sum_congr rfl
      intro x _
      rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one, Complex.norm_intCast]

/-- An integral nonzero Fourier coefficient gives the sharp L1 lower bound. -/
theorem virtualChar_l1 {ι : Type*} [Fintype ι]
    (H : ι → AddSubgroup (ZMod L)) (a : ι → ℤ)
    (hn : (virtualChar L H a) ≠ 0) :
    (L:ℤ) ≤ ∑ x : ZMod L, |virtualChar L H a x| := by
  classical
  obtain ⟨k,hk⟩ := transform_nonzero L _ hn
  obtain ⟨b,hb⟩ := transform_integral L H a k
  have hbn : b≠0 := by
    intro h
    apply hk
    simp [hb,h]
  have hb1 : 1≤|b| := by
    rcases abs_cases b with ⟨hh,hh'⟩ | ⟨hh,hh'⟩ <;> omega
  have hbound := transform_bound L (virtualChar L H a) k
  rw [hb, norm_mul, Complex.norm_natCast, Complex.norm_intCast] at hbound
  have hbR : (1:ℝ) ≤ |(b:ℝ)| := by exact_mod_cast hb1
  have hh := mul_le_mul_of_nonneg_left hbR (Nat.cast_nonneg L : (0:ℝ)≤L)
  rw [mul_one] at hh
  have h := hh.trans hbound
  exact_mod_cast h

/-- Canonical subgroup of residues divisible by a divisor of the period. -/
def divisorSubgroup (d : ℕ) (h : d∣L) : AddSubgroup (ZMod L) :=
  (ZMod.castHom h (ZMod d)).toAddMonoidHom.ker

theorem mem_divisorSubgroup (d : ℕ) (h : d∣L) (x : ZMod L) :
    x ∈ divisorSubgroup L d h ↔ d∣x.val := by
  change ZMod.castHom h (ZMod d) x = 0 ↔ _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

theorem divisorSubgroup_index (d : ℕ) (h : d∣L) :
    (divisorSubgroup L d h).index = d := by
  have hd : d≠0 := (Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero (NeZero.ne L))).ne'
  let : NeZero d := ⟨hd⟩
  let f := (ZMod.castHom h (ZMod d)).toAddMonoidHom
  have hs : Function.Surjective f := by
    intro x
    refine ⟨(x.val : ZMod L), ?_⟩
    change ZMod.castHom h (ZMod d) (x.val : ZMod L) = x
    rw [map_natCast, ZMod.natCast_zmod_val]
  change f.ker.index = d
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hs]
  simp

/-- The divisor expansion on one cyclic period is a virtual character. -/
noncomputable def periodicGhost (a : ℕ→ℤ) (x : ZMod L) : ℤ :=
  ∑ d ∈ L.divisors, if d∣x.val then (d:ℤ)*a d else 0

theorem periodicGhost_eq_virtual (a : ℕ→ℤ) :
    periodicGhost L a = virtualChar L
      (fun d : {d // d∈L.divisors} => divisorSubgroup L d (Nat.dvd_of_mem_divisors d.2))
      (fun d => a d) := by
  classical
  funext x
  unfold periodicGhost virtualChar
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro d _
  rw [mem_divisorSubgroup, divisorSubgroup_index]
  split_ifs <;> rfl

theorem complete_period_l1 (a : ℕ → ℤ) (hne : periodicGhost L a ≠ 0) :
    (L:ℤ) ≤ ∑ x : ZMod L, |periodicGhost L a x| := by
  rw [periodicGhost_eq_virtual L a] at hne ⊢
  exact virtualChar_l1 L _ _ hne

end ElasticMathematics.Fourier035
