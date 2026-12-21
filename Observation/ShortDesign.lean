module

public import Observation.ShortStages
public import Observation.ShortGrowth
public import Observation.Main
public import Observation.HorizonRate

@[expose] public section


/-! A simultaneous finite design for the ordinary signed family. -/
namespace Observation.Short
open Family Prefix Sparse Finset Filter
noncomputable section

def Distinguishes (D : ℕ) (A : Finset ℕ) : Prop :=
  (∀ n ∈ A, 0 < n) ∧
  ∀ x y : Words D false, (∀ n ∈ A, x.val n = y.val n) → x = y

/-- The index 0 is a bookkeeping convention only. -/
def gap {D : ℕ} (x y : Words D false) (d : ℕ) : ℤ :=
  if d = 0 then 0 else coeff x d - coeff y d

theorem gap_read {D : ℕ} (x y : Words D false) (n : ℕ) :
    word id (gap x y) n = x.val n - y.val n := by
  rw [eq_word x,eq_word y, ← word_sub]
  refine sum_congr rfl (fun d hd => ?_)
  simp only [gap,ite_eq_right (Nat.pos_of_mem_divisors hd).ne',Pi.sub_apply]

theorem gap_signed {D : ℕ} (x y : Words D false) :
    Signed id (2*D) (gap x y) := by
  intro i _
  rw [gap_read]
  apply (abs_sub _ _).trans
  have hx := value_bound x i
  have hy := value_bound y i
  omega

theorem inside {X : ℕ} {b : Coeff} (hb : Signed id X b) :
    ∀ d, 0 < d → b d ≠ 0 → d ≤ X * cap X := by
  intro d hd hne
  have hl : d ≤ X*d.divisors.card := active_bound id X b hb d hd hne
  exact hl.trans (Nat.mul_le_mul_left _ (cap_le hd (hl.trans
    (Nat.mul_le_mul_right _ (by omega : X ≤ 2*X)))))

/-- q0 is the budget of any unconstrained design. The construction
transports it to the small grid and supplements it by a fixed test menu. -/
theorem finite_design {D Y q0 : ℕ} (hd : 0 < D) (hy : 0 < Y)
    (ht : 2*D * cap (2*D) < Y^3) (hfix : Fixed D false q0) :
    let X := 2*D
    let U := X * cap X
    ∃ A : Finset ℕ, Distinguishes D A ∧
      A.card ≤ q0 + total X Y U (price X) ∧ ∀ n ∈ A, n ≤ U^(3*Y) := by
  intro X U
  have hx : 0 < X := by dsimp [X]; omega
  have hu : 0 < U := mul_pos hx (cap_pos hx)
  obtain ⟨f,hf,hsmall⟩ := small_grid (Period.small_pos U Y).ne' hfix
  obtain ⟨Z,hz,hr,hk⟩ := stages hx hu hy ht
  let A := univ.image f
  have hA : A.card ≤ q0 := card_image_le.trans (by simp)
  have hF : ∀ n ∈ A, 0 < n ∧ n ≤ U^(3*Y) := by
    intro n hn
    obtain ⟨j,_,rfl⟩ := mem_image.mp hn
    have h := Nat.le_of_dvd (Period.small_pos U Y) (Nat.mem_divisors.mp (hf j)).1
    exact ⟨Nat.pos_of_mem_divisors (hf j),h.trans ((small_upper _ hu).trans
      (Nat.pow_le_pow_right hu (by omega)))⟩
  have hw : ∀ n ∈ A ∪ Z, 0 < n ∧ n ≤ U^(3*Y) := fun n hn =>
    (mem_union.mp hn).elim (hF n) (hr n)
  refine ⟨A ∪ Z,⟨fun n hn => (hw n hn).1,?_⟩,
    (card_union_le _ _).trans (Nat.add_le_add hA hz), fun n hn => (hw n hn).2⟩
  intro x y he
  have hg := gap_signed x y
  have hs := hsmall x y (fun j => he _ (mem_union_left _
    (show f j ∈ A from mem_image_of_mem f (mem_univ j))))
  have hzero : ∀ d, 0 < d → gap x y d = 0 := by
    refine hk (gap x y) ?_ (by simp [gap]) hg (inside hg) ?_
    · intro n hn
      rw [gap_read,he n (mem_union_right _ hn),sub_self]
    · intro n hn
      rw [gap_read,hs n hn,sub_self]
  apply Subtype.ext
  funext n
  rw [← sub_eq_zero,← gap_read]
  exact sum_eq_zero (fun d hd => by rw [hzero d (Nat.pos_of_mem_divisors hd),mul_zero])

/-- Simultaneous upper bounds for a single finite set of ordinary readings. -/
theorem upper (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∃ A : Finset ℕ, Distinguishes D A ∧
      (A.card:ℝ) ≤ (D:ℝ)^(2/3+ε) ∧
      ∀ n ∈ A, Real.log n ≤ (D:ℝ)^(1/3+ε) := by
  filter_upwards [eventually_gt_atTop 0, absorb ε he, fixed_upper false (ε/2)
    (by positivity)] with D hd hs hf
  let X := 2*D
  let U := X * cap X
  let Y := ⌈(U:ℝ)^((1:ℝ)/3)⌉₊ + 1
  have hx : 0 < X := by dsimp [X]; omega
  have hu : 0 < U := Nat.mul_pos hx (cap_pos hx)
  have hy : 0 < Y := Nat.succ_pos _
  obtain ⟨hc,hl,hq⟩ := hs
  obtain ⟨q0,hq0,hfix⟩ := hf.2
  have hq' : (q0:ℝ) ≤ (D:ℝ)^(2/3+ε/2) := hq0
  obtain ⟨A,hA,ha,hm⟩ := finite_design (Y:=Y) hd hy hc hfix
  refine ⟨A,hA,?_,?_⟩
  · apply (Nat.cast_le.mpr ha).trans
    rw [Nat.cast_add]
    exact (add_le_add hq' (total_le X Y U (price X) hy hu)).trans hq
  intro n hn
  refine (Real.log_le_log (Nat.cast_pos.mpr (hA.1 n hn)) (Nat.cast_le.mpr (hm n hn))).trans ?_
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  exact hl

end
end Observation.Short
