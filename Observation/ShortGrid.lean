module

public import Observation.ProjectedDesign

@[expose] public section


/-!
# Restricting recovery to a divisor grid

One can project a fixed design onto the divisor grid of any nonzero L, with
the same length. For the sparse surviving class one can also compress that
design using only the number of active indices inside the grid.
-/

namespace Observation.Short

open Prefix Finset Family Sparse Projection

def truncate (L : ℕ) (b : ℕ → ℤ) (d : ℕ) : ℤ := if d ∣ L then b d else 0

theorem truncate_word (L : ℕ) (b : ℕ → ℤ) {v : ℕ} (hv : 0 < v) :
    word id (truncate L b) v = word id b (v.gcd L) := by
  rw [restrict_reading b L hv.ne', word]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : d ∣ L <;> simp [truncate,h]

theorem truncate_signed {D : ℕ} {b : ℕ → ℤ} (L : ℕ) (hb : Signed id D b) :
    Signed id D (truncate L b) := by
  intro n hn
  rw [truncate_word L b hn]
  exact hb _ (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left hn.ne'))

theorem small_grid {D L q : ℕ} (hL : L ≠ 0) (h : Fixed D false q) :
    ∃ f : Fin q → ℕ, (∀ j, f j ∈ L.divisors) ∧ ∀ x y : Words D false,
      (∀ j, x.val (f j) = y.val (f j)) → ∀ v ∈ L.divisors, x.val v = y.val v := by
  obtain ⟨f,hf,hsep⟩ := h
  let r (x : Words D false) : Words D false :=
    ⟨_,_,truncate_signed L (signed x),rfl⟩
  have rv (x : Words D false) {n : ℕ} (hn : 0 < n) : (r x).val n = x.val (n.gcd L) := by
    rw [eq_word x]
    exact truncate_word L _ hn
  refine ⟨fun j => (f j).gcd L, fun j =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hL⟩, ?_⟩
  intro x y he v hv
  have hr : r x = r y := by
    by_contra hn
    obtain ⟨j,hj⟩ := hsep _ _ hn
    rw [rv x (hf j), rv y (hf j)] at hj
    exact hj (he j)
  have hp := Nat.pos_of_mem_divisors hv
  have hval := congrFun (congrArg Subtype.val hr) v
  rwa [rv x hp,rv y hp,Nat.gcd_eq_left (Nat.mem_divisors.mp hv).1] at hval

theorem grid {D L m q : ℕ} (hd : 0 < D) (hL : L ≠ 0)
    (hq : 2*Real.log ((((D*cap D+1)*(2*(D*cap D)+1)) ^ m : ℕ) : ℝ) <
      (q:ℝ)*(1/(cap D:ℝ)^3)) :
    ∃ f : Fin q → ℕ, (∀ j, f j ∈ L.divisors) ∧ ∀ b : ℕ → ℤ,
      Signed id D b → (L.divisors.filter fun d => b d ≠ 0).card ≤ m →
      (∀ j, word id b (f j) = 0) → ∀ d ∈ L.divisors, b d = 0 := by
  classical
  let X := {b : ℕ → ℤ // Signed id D b ∧ (∀ d, b d ≠ 0 → d ∣ L) ∧
    (L.divisors.filter fun d => b d ≠ 0).card ≤ m}
  let z : X := ⟨fun _ => 0,by intro n _; simp [word],by simp,by simp⟩
  letI : Nonempty X := ⟨z⟩
  have cover (x : X) (d : ℕ) (hne : x.val d ≠ 0) :
      d ∣ L ∧ d.divisors.card ≤ cap D := by
    have hdiv := x.property.2.1 d hne
    have hp := Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hL)
    exact ⟨hdiv,cap_le hp ((active_bound id D _ x.property.1 d hp hne).trans
      (Nat.mul_le_mul_right _ (show D ≤ 2*D by omega)))⟩
  have inj (x y : X) (h : ∀ d, 0 < d → x.val d = y.val d) : x = y := by
    have hz (u : X) : u.val 0 = 0 := by
      by_contra hn
      exact hL (zero_dvd_iff.mp (cover u 0 hn).1)
    apply Subtype.ext
    funext d
    rcases Nat.eq_zero_or_pos d with rfl|hp
    · rw [hz x,hz y]
    exact h d hp
  let emb (x : X) : Words D false := ⟨_,_,x.property.1,rfl⟩
  letI : Fintype X := Fintype.ofInjective emb (by
    intro x y he
    exact inj _ _ (fun d hp => unique_expansion id (fun _ hi => hi) _ _ d hp
      (fun i _ _ => congrFun (congrArg Subtype.val he) i)))
  have hcard : Fintype.card X ≤ ((D*cap D+1)*(2*(D*cap D)+1))^m := by
    refine Queries.sparse_card_bound (fun x : X => x.val) _ _ _ inj ?_
    intro x
    refine ⟨L.divisors.filter (fun d => x.val d ≠ 0),x.property.2.2,?_,?_⟩
    · intro d _ hn
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(cover x d hn).1,hL⟩, hn⟩
    intro d hh
    obtain ⟨hv,hne⟩ := mem_filter.mp hh
    exact small_coeff x.property.1 d ((mem_support x.property.1 d).mpr
      ⟨Nat.pos_of_mem_divisors hv,hne⟩)
  have hbudget := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (Real.log_le_log
      (show (0:ℝ) < Fintype.card X by positivity) (Nat.cast_le.mpr hcard))
      (by norm_num : (0:ℝ) ≤ 2)) hq
  obtain ⟨w,hw,hs,ht⟩ := Corner.exists_detect L hL
  obtain ⟨f,hf,hsep⟩ := Queries.separated_on L.divisors w
    (fun x : X => word id x.val) _ q hw.1 hs (Design.prob_le_one (cap_pos hd))
    (fun x y hxy => grid_prob hL w ht _ _ (fun d h => by
      by_cases hn : x.val d = 0
      · exact cover y d (fun h0 => h (hn.trans h0.symm))
      exact cover x d hn) (fun h => hxy (Subtype.ext h))) hbudget
  refine ⟨f,hf,?_⟩
  intro b hb hm he d hd'
  let r : X := ⟨truncate L b,truncate_signed L hb,
    fun i hn => by by_contra hh; exact hn (ite_eq_right hh), by
      refine le_trans (card_le_card ?_) hm
      intro i hi
      obtain ⟨hiv,hne⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hiv,by simpa only [truncate,ite_eq_left (Nat.mem_divisors.mp hiv).1] using hne⟩⟩
  have hr : r = z := by
    by_contra hn
    obtain ⟨j,hj⟩ := hsep _ _ hn
    apply hj
    change word id (truncate L b) (f j) = word id (fun _ => 0) (f j)
    rw [truncate_word L b (Nat.pos_of_mem_divisors (hf j)),
      Nat.gcd_eq_left (Nat.mem_divisors.mp (hf j)).1,he]
    simp [word]
  have hg : truncate L b d = 0 := congrFun (congrArg Subtype.val hr) d
  simpa only [truncate,ite_eq_left (Nat.mem_divisors.mp hd').1] using hg

/-- With an empty support budget one can use an empty list, so large scales
pay no rounding overhead. -/
theorem grid_or_empty {D L m q : ℕ} (hd : 0 < D) (hL : L ≠ 0)
    (hq : m = 0 ∨ 2*Real.log ((((D*cap D+1)*(2*(D*cap D)+1)) ^ m : ℕ) : ℝ) <
      (q:ℝ)*(1/(cap D:ℝ)^3)) :
    ∃ f : Fin q → ℕ, (∀ j, f j ∈ L.divisors) ∧ ∀ b : ℕ → ℤ,
      Signed id D b → (L.divisors.filter fun d => b d ≠ 0).card ≤ m →
      (∀ j, word id b (f j) = 0) → ∀ d ∈ L.divisors, b d = 0 := by
  rcases hq with rfl|hq
  · refine ⟨fun _ => L, fun _ => Nat.mem_divisors.mpr ⟨dvd_rfl,hL⟩,?_⟩
    intro b _ hm _ d hd'
    by_contra hne
    exact not_lt.mpr hm (card_pos.mpr ⟨d,mem_filter.mpr ⟨hd',hne⟩⟩)
  exact grid hd hL hq

/-- Four readings isolate the part above both thresholds, even when
the support budget is so small that the two-block region must be empty. -/
theorem cross_grid {D L A B M q : ℕ}
    (hd : 0 < D) (hL : L ≠ 0) (hm : 0 < M)
    (hscale : ∀ d ∈ L.divisors, ¬ d ∣ A → ¬ d ∣ B → M ≤ d)
    (hq : D^2*cap D^3/M^2 = 0 ∨
      2*Real.log ((((D*cap D+1)*(2*(D*cap D)+1)) ^ (D^2*cap D^3/M^2) : ℕ) : ℝ) <
      (q:ℝ)*(1/(cap D:ℝ)^3)) :
    ∃ f : Fin q → ℕ, (∀ j, f j ∈ L.divisors) ∧ ∀ b : ℕ → ℤ,
      Signed id D b → (∀ j, Projection.sample A B (word id b) (f j) = 0) →
      ∀ d : ℕ, d ∣ L → ¬d ∣ A → ¬d ∣ B → b d = 0 := by
  rcases hq with hq|hq
  · refine ⟨fun _ => L,fun _ => Nat.mem_divisors.mpr ⟨dvd_rfl,hL⟩,?_⟩
    intro b hb _ d hdl ha hb'
    have he := (Nat.le_div_iff_mul_le (pow_pos hm 2)).mpr (Projection.sparsity hL hb hscale)
    rw [hq] at he
    by_contra hn
    exact not_lt.mpr he (card_pos.mpr ⟨d,mem_terms.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdl,hL⟩,hn,ha,hb'⟩⟩)
  obtain ⟨f,hf,hsep⟩ := Projection.design hL hd hm hscale hq
  refine ⟨f,hf,?_⟩
  intro b hb hh d hdl ha hb'
  let x : Words D false := ⟨_,b,hb,rfl⟩
  have hz : Signed id D (fun _ => 0) := by intro i _; simp [word]
  let z : Words D false := ⟨_,_,hz,rfl⟩
  have he := hsep x z (fun j => by
    change Projection.sample A B (word id b) (f j) =
      Projection.sample A B (word id (fun _ => 0)) (f j)
    rw [hh j]
    simp [Projection.sample, word])
  have hp := Nat.pos_of_dvd_of_pos hdl (Nat.pos_of_ne_zero hL)
  have hc : coeff x d = coeff z d := by
    simpa only [cross,ite_eq_left (show d ∣ L ∧ ¬d ∣ A ∧ ¬d ∣ B from ⟨hdl,ha,hb'⟩)]
      using congrFun he d
  have hx : coeff x d = b d := unique_expansion id (fun _ h => h) _ _ d hp
    (fun i _ _ => congrFun (eq_word x).symm i)
  have hy : coeff z d = (fun _ : ℕ => (0:ℤ)) d := unique_expansion id (fun _ h => h) _ _ d hp
    (fun i _ _ => congrFun (eq_word z).symm i)
  exact hx.symm.trans (hc.trans hy)

end Observation.Short
