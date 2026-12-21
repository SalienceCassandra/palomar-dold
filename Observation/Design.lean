module

public import Observation.Corner
public import Observation.Queries
public import Observation.Prefix

@[expose] public section


/-! From the corner lemma to simultaneous designs on finite classes
of weighted divisor expansions. No assumptions of independent coefficients
or absence of signed cancellation are needed. -/

namespace Observation.Design

open Finset Observation.Prefix Observation.Corner

theorem prob_le_one {T : ℕ} (hT : 0 < T) : 1 / (T : ℝ)^3 ≤ 1 :=
  one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ (by exact_mod_cast hT)) |>.trans_eq (div_one 1)

/-- A bound for the chance of separating each pair under one common law.
Only numbers that can carry a nonzero coefficient need to be covered. -/
theorem pair_prob {D T L : ℕ} (a : ℕ → ℕ) (ha : ∀ d, 0 < d → 0 < a d)
    (hc : ∀ d : ℕ, 0 < d → a d ≤ D*d.divisors.card → d ∣ L ∧ d.divisors.card ≤ T)
    (hL : L ≠ 0) (w : ℕ → ℝ) (hw : Detect L w)
    (b c : ℕ → ℤ) (hb : Signed a D b) (hg : Signed a D c)
    (hin : ∃ n, 0 < n ∧ word a b n ≠ word a c n) :
    1 / (T : ℝ)^3 ≤ ∑ v ∈ L.divisors, if word a b v ≠ word a c v then w v else (0:ℝ) := by
  have covered (d : ℕ) (hd : 0 < d) (hne : b d ≠ c d) :
      d ∣ L ∧ d.divisors.card ≤ T := by
    by_cases he : b d = 0
    · exact hc d hd (active_bound a D c hg d hd (he ▸ Ne.symm hne))
    · exact hc d hd (active_bound a D b hb d hd he)
  let S := L.divisors.filter (fun i => b i ≠ c i)
  have hn : S.Nonempty := by
    obtain ⟨n,_,hne⟩ := hin
    by_contra h
    exact hne (sum_congr rfl (fun i hi => by
      by_cases hh : b i = c i
      · rw [hh]
      · have hv := covered i (Nat.pos_of_mem_divisors hi) hh
        exact (h ⟨i, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv.1, hL⟩,hh⟩⟩).elim))
  let d := S.max' hn
  have hd : d ∈ S := max'_mem _ _
  obtain ⟨hdL,hdne⟩ := mem_filter.mp hd
  have hdpos := Nat.pos_of_mem_divisors hdL
  have ht := (covered d hdpos hdne).2
  let f := fun i => (a i : ℝ) * ((b i : ℝ) - (c i : ℝ))
  have act : Active L f d := by
    refine ⟨(Nat.mem_divisors.mp hdL).1, ?_, ?_⟩
    · exact mul_ne_zero (by exact_mod_cast (ha d hdpos).ne') (sub_ne_zero.mpr
        (by exact_mod_cast hdne))
    · intro i hi hui hiu
      by_cases he : b i = c i
      · simp [f, he]
      have hiL := Nat.mem_divisors.mpr ⟨hi,hL⟩
      have hil : i ≤ d := le_max' S i (mem_filter.mpr ⟨hiL, he⟩)
      exact (hiu (le_antisymm hil (Nat.le_of_dvd (Nat.pos_of_mem_divisors hiL) hui))).elim
  have hτ : (0:ℝ) < d.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr (show d.divisors.Nonempty from
      ⟨d, Nat.mem_divisors.mpr ⟨dvd_rfl,hdpos.ne'⟩⟩)
  refine (one_div_le_one_div_of_le (pow_pos hτ 3)
    (pow_le_pow_left₀ (le_of_lt hτ) (by exact_mod_cast ht) 3)).trans
    ((hw _ _ act).trans_eq ?_)
  refine sum_congr rfl fun v _ => ?_
  have hv : reading f v = (word a b v : ℝ) - (word a c v : ℝ) := by
    simp only [reading, word, f, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_sub,
      sum_sub_distrib]
  simp [hit, hv, sub_ne_zero, mul_ite]

theorem weighted {X : Type*} [Fintype X] {D T L q : ℕ} (a : ℕ → ℕ)
    (ha : ∀ d, 0 < d → 0 < a d)
    (hc : ∀ d : ℕ, 0 < d → a d ≤ D*d.divisors.card → d ∣ L ∧ d.divisors.card ≤ T)
    (hT : 0 < T) (hL : L ≠ 0)
    (b : X → ℕ → ℤ) (hb : ∀ x, Signed a D (b x))
    (hin : ∀ x y, x ≠ y → ∃ n, 0 < n ∧ word a (b x) n ≠ word a (b y) n)
    (hq : 2*Real.log (Fintype.card X) < q*(1/(T:ℝ)^3)) :
    ∃ f : Fin q → ℕ, (∀ j, f j ∈ L.divisors) ∧
      ∀ x y, x ≠ y → ∃ j, word a (b x) (f j) ≠ word a (b y) (f j) := by
  obtain ⟨w,hw,hs,hd⟩ := exists_detect L hL
  exact Queries.separated_on L.divisors w (fun x => word a (b x)) _ q hw.1 hs
    (prob_le_one hT)
    (fun x y hxy => pair_prob a ha hc hL w hd _ _ (hb x) (hb y) (hin x y hxy)) hq

theorem weighted_robust {X : Type*} [Fintype X] {D T L q : ℕ} (a : ℕ → ℕ)
    (ha : ∀ d, 0 < d → 0 < a d)
    (hc : ∀ d : ℕ, 0 < d → a d ≤ D*d.divisors.card → d ∣ L ∧ d.divisors.card ≤ T)
    (hT : 0 < T) (hL : L ≠ 0)
    (b : X → ℕ → ℤ) (hb : ∀ x, Signed a D (b x))
    (hin : ∀ x y, x ≠ y → ∃ n, 0 < n ∧ word a (b x) n ≠ word a (b y) n)
    (hq : 8*(2*Real.log (Fintype.card X)) < q*(1/(T:ℝ)^3)) :
    ∃ f : Fin q → ℕ, (∀ j, f j ∈ L.divisors) ∧ ∀ x y, x ≠ y →
      q*(1/(T:ℝ)^3)/2 <
        ((univ.filter fun j => word a (b x) (f j) ≠ word a (b y) (f j)).card : ℝ) := by
  obtain ⟨w,hw,hs,hd⟩ := exists_detect L hL
  exact Queries.robust_on L.divisors w (fun x => word a (b x)) _ q hw.1 hs
    (prob_le_one hT)
    (fun x y hxy => pair_prob a ha hc hL w hd _ _ (hb x) (hb y) (hin x y hxy)) hq

private theorem cover {D T : ℕ}
    (ht : ∀ d : ℕ, 0 < d → d ≤ 2*D*d.divisors.card → d.divisors.card ≤ T)
    (d : ℕ) (hd : 0 < d) (he : id d ≤ D * d.divisors.card) :
    d ∣ (D*T).factorial ∧ d.divisors.card ≤ T := by
  have hτ := ht d hd (he.trans (Nat.mul_le_mul_right _ (show D ≤ 2*D by omega)))
  exact ⟨Nat.dvd_factorial hd (he.trans (Nat.mul_le_mul_left D hτ)), hτ⟩

theorem dold {X : Type*} [Fintype X] {D T q : ℕ} (hT : 0 < T)
    (ht : ∀ d : ℕ, 0 < d → d ≤ 2*D*d.divisors.card → d.divisors.card ≤ T)
    (b : X → ℕ → ℤ) (hb : ∀ x, Signed id D (b x))
    (hin : ∀ x y, x ≠ y → ∃ n, 0 < n ∧ word id (b x) n ≠ word id (b y) n)
    (hq : 2*Real.log (Fintype.card X) < q*(1/(T:ℝ)^3)) :
    ∃ f : Fin q → ℕ, (∀ j, 0 < f j) ∧
      ∀ x y, x ≠ y → ∃ j, word id (b x) (f j) ≠ word id (b y) (f j) := by
  obtain ⟨f,hf,hs⟩ := weighted id (fun _ h => h) (cover ht) hT
    (Nat.factorial_ne_zero _) b hb hin hq
  exact ⟨f,fun j => Nat.pos_of_mem_divisors (hf j),hs⟩

theorem dold_robust {X : Type*} [Fintype X] {D T q : ℕ} (hT : 0 < T)
    (ht : ∀ d : ℕ, 0 < d → d ≤ 2*D*d.divisors.card → d.divisors.card ≤ T)
    (b : X → ℕ → ℤ) (hb : ∀ x, Signed id D (b x))
    (hin : ∀ x y, x ≠ y → ∃ n, 0 < n ∧ word id (b x) n ≠ word id (b y) n)
    (hq : 8*(2*Real.log (Fintype.card X)) < q*(1/(T:ℝ)^3)) :
    ∃ f : Fin q → ℕ, (∀ j, 0 < f j) ∧ ∀ x y, x ≠ y →
      q*(1/(T:ℝ)^3)/2 <
        ((univ.filter fun j => word id (b x) (f j) ≠ word id (b y) (f j)).card : ℝ) := by
  obtain ⟨f,hf,hs⟩ := weighted_robust id (fun _ h => h) (cover ht) hT
    (Nat.factorial_ne_zero _) b hb hin hq
  exact ⟨f,fun j => Nat.pos_of_mem_divisors (hf j),hs⟩

end Observation.Design
