module

public import Observation.ProjectedDesign

@[expose] public section


/-! Finite menus combine by union. We charge only distinct positive readings.
Both the reading count and the horizon are kept in the type of each result. -/
noncomputable section
namespace Observation.Short
open Finset Prefix Sparse

def price (D : ℕ) : ℕ :=
  let U := D * cap D
  ⌈(2*Real.log (((U+1)*(2*U+1):ℕ):ℝ)+1)*(cap D:ℝ)^3⌉₊

/-- Zero support costs nothing. This exception is essential when many
pairs of blocks are geometrically unable to support an active term. -/
theorem pay {D : ℕ} (hd : 0 < D) (m : ℕ) :
    m = 0 ∨ 2*Real.log ((((D*cap D+1)*(2*(D*cap D)+1)) ^ m : ℕ) : ℝ) <
      ((price D*m:ℕ):ℝ)*(1/(cap D:ℝ)^3) := by
  rcases Nat.eq_zero_or_pos m with h|h
  · exact Or.inl h
  right
  have ht := cap_pos hd
  have htp : 0 < (cap D:ℝ)^3 := by positivity
  let a : ℝ := Real.log (((D*cap D+1)*(2*(D*cap D)+1):ℕ):ℝ)
  have hp : (2*a+1)*(cap D:ℝ)^3 ≤ price D := Nat.le_ceil _
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_mul (price D),← mul_div_assoc, mul_one,
    lt_div_iff₀ htp]
  change 2*((m:ℝ)*a)*(cap D:ℝ)^3 < price D * (m:ℝ)
  have hm : (0:ℝ) < m := by exact_mod_cast h
  calc
    _ = (2*a*(cap D:ℝ)^3) * m := by ring
    _ < ((2*a+1)*(cap D:ℝ)^3) * m :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) htp) hm
    _ ≤ _ := mul_le_mul_of_nonneg_right hp hm.le

abbrev Coeff := ℕ → ℤ
def Tests (H q : ℕ) (goal : Coeff → Prop) : Prop :=
  ∃ A : Finset ℕ, A.card ≤ q ∧ (∀ n ∈ A, 0 < n ∧ n ≤ H) ∧
    ∀ b : Coeff, (∀ n ∈ A, word id b n = 0) → goal b

theorem Tests.map {H q : ℕ} {g h : Coeff → Prop} (a : Tests H q g)
    (f : ∀ b, g b → h b) : Tests H q h := by
  obtain ⟨A,hq,hH,ha⟩ := a
  exact ⟨A,hq,hH,fun b hv => f b (ha b hv)⟩

theorem Tests.join {H q r : ℕ} {g h : Coeff → Prop} (a : Tests H q g)
    (c : Tests H r h) : Tests H (q+r) (fun b => g b ∧ h b) := by
  obtain ⟨A,hq,hH,ha⟩ := a
  obtain ⟨B,hr,hB,hb⟩ := c
  refine ⟨A ∪ B,(card_union_le _ _).trans (Nat.add_le_add hq hr),?_,?_⟩
  · intro n hn
    exact (mem_union.mp hn).elim (hH n) (hB n)
  · intro b hz
    exact ⟨ha b (fun n hn => hz n (mem_union_left _ hn)),
      hb b (fun n hn => hz n (mem_union_right _ hn))⟩

theorem combine {H : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℕ)
    (g : ι → Coeff → Prop) (h : ∀ i ∈ s, Tests H (c i) (g i)) :
    Tests H (∑ i ∈ s, c i) (fun b => ∀ i ∈ s, g i b) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp⟩
  | @insert i t hi ih =>
    rw [sum_insert hi]
    have a := h i (mem_insert_self _ _)
    have z := ih (fun j hj => h j (mem_insert_of_mem hj))
    exact (a.join z).map (fun b hb => by simpa only [forall_mem_insert] using hb)

theorem tests_grid {H q L : ℕ} (hL : L ≤ H) (f : Fin q → ℕ)
    (hf : ∀ j, f j ∈ L.divisors) :
    Tests H q (fun b => ∀ j, word id b (f j) = 0) := by
  refine ⟨univ.image f,(card_image_le.trans (by simp)),?_,?_⟩
  · intro n hn
    obtain ⟨j,_,rfl⟩ := mem_image.mp hn
    exact ⟨Nat.pos_of_mem_divisors (hf j),(Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp (hf j)).2) (Nat.mem_divisors.mp (hf j)).1).trans hL⟩
  exact fun b h j => h _ (mem_image_of_mem _ (mem_univ _))

theorem four_grid {H q L : ℕ} (A B : ℕ) (hL : L ≤ H) (f : Fin q → ℕ)
    (hf : ∀ j, f j ∈ L.divisors) :
    Tests H (4*q) (fun b => ∀ j, Projection.sample A B (word id b) (f j) = 0) := by
  have gg (a : ℕ) := tests_grid hL (fun j => (f j).gcd a) (fun j =>
    Nat.mem_divisors.mpr ⟨(Nat.gcd_dvd_left _ _).trans (Nat.mem_divisors.mp (hf j)).1,
      (Nat.mem_divisors.mp (hf j)).2⟩)
  rw [show 4*q = q+q+(q+q) by omega]
  refine (((tests_grid hL f hf).join (gg A)).join ((gg B).join (gg (A.gcd B)))).map ?_
  intro b hb j
  simp only [Projection.sample, hb.1.1 j, hb.1.2 j, hb.2.1 j, hb.2.2 j, sub_zero, add_zero]
end Observation.Short
