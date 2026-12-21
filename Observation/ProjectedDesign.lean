module

public import Observation.Projection
public import Observation.Design
public import Observation.Family

@[expose] public section


/-! # A fixed four-reading design on each projected divisor grid. -/
noncomputable section
namespace Observation.Projection
open Finset Prefix Sparse Corner Family

theorem grid_prob {T L : ℕ} (hL : L ≠ 0) (w : ℕ → ℝ) (hw : Detect L w)
    (b c : ℕ → ℤ)
    (covered : ∀ d : ℕ, b d ≠ c d → d ∣ L ∧ d.divisors.card ≤ T)
    (hne : b ≠ c) :
    1 / (T : ℝ)^3 ≤ ∑ v ∈ L.divisors, if word id b v ≠ word id c v then w v else (0:ℝ) := by
  let S := L.divisors.filter (fun i => b i ≠ c i)
  have hn : S.Nonempty := by
    obtain ⟨n,hn⟩ := Function.ne_iff.mp hne
    exact ⟨n,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(covered n hn).1,hL⟩,hn⟩⟩
  let d := S.max' hn
  have hd : d ∈ S := max'_mem _ _
  obtain ⟨hdL,hdne⟩ := mem_filter.mp hd
  have hdpos := Nat.pos_of_mem_divisors hdL
  have ht := (covered d hdne).2
  let f := fun (i : ℕ) => (i : ℝ) * ((b i : ℝ) - (c i : ℝ))
  have act : Active L f d := by
    refine ⟨(Nat.mem_divisors.mp hdL).1, ?_, ?_⟩
    · exact mul_ne_zero (by exact_mod_cast hdpos.ne') (sub_ne_zero.mpr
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
  have hv : reading f v = (word id b v : ℝ) - (word id c v : ℝ) := by
    simp only [reading, word, id_eq, f, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_sub,
      sum_sub_distrib]
  simp [hit, hv, sub_ne_zero, mul_ite]

def sample (A B : ℕ) (h : ℕ → ℤ) (v : ℕ) :=
  h v - h (v.gcd A) - h (v.gcd B) + h (v.gcd (A.gcd B))

theorem design {L A B D M q : ℕ} (hL : L ≠ 0) (hd : 0 < D) (hm : 0 < M)
    (hscale : ∀ d ∈ L.divisors, ¬ d ∣ A → ¬ d ∣ B → M ≤ d)
    (hq : 2 * Real.log ((((D*cap D+1)*(2*(D*cap D)+1)) ^
      (D^2 * cap D^3 / M^2) : ℕ) : ℝ) < (q:ℝ)*(1/(cap D:ℝ)^3)) :
    ∃ f : Fin q → ℕ, (∀ j, f j ∈ L.divisors) ∧
      ∀ x y : Words D false, (∀ j, sample A B x.val (f j) = sample A B y.val (f j)) →
        cross L A B (coeff x) = cross L A B (coeff y) := by
  classical
  let g := fun x : Words D false => cross L A B (coeff x)
  let X := Set.range g
  letI : Fintype X := (Set.finite_range g).fintype
  have info (x : Words D false) (d : ℕ) (hn : g x d ≠ 0) :
      d ∈ terms L A B (coeff x) ∧ d.divisors.card ≤ cap D := by
    have hh : d ∣ L ∧ ¬ d ∣ A ∧ ¬ d ∣ B := by
      by_contra hf
      exact hn (ite_eq_right hf)
    have hp := Nat.pos_of_dvd_of_pos hh.1 (Nat.pos_of_ne_zero hL)
    refine ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hh.1,hL⟩,hn⟩,cap_le hp ?_⟩
    have hg : coeff x d ≠ 0 := by simpa only [g,cross,ite_eq_left hh] using hn
    exact (active_bound id D _ (signed x) d hp hg).trans
      (Nat.mul_le_mul_right _ (show D ≤ 2*D by omega))
  have hcard : Fintype.card X ≤ ((D*cap D+1)*(2*(D*cap D)+1))^(D^2*cap D^3/M^2) := by
    refine Queries.sparse_card_bound (fun x : X => x.val) _ _ _ ?_ ?_
    · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
      apply Subtype.ext
      funext d
      rcases Nat.eq_zero_or_pos d with rfl|hp
      · simp [g,cross,hL]
      exact h d hp
    rintro ⟨_,x,rfl⟩
    refine ⟨terms L A B (coeff x), (Nat.le_div_iff_mul_le (by positivity)).mpr
      (sparsity hL (signed x) hscale),fun d _ hn => (info x d hn).1,?_⟩
    intro d hd'
    obtain ⟨hv,hne,ha,hb⟩ := mem_terms.mp hd'
    have hdiv := (Nat.mem_divisors.mp hv).1
    simp only [g,cross,hdiv,ha,hb,not_false_eq_true,true_and,ite_true]
    exact small_coeff (signed x) d ((mem_support (signed x) d).mpr
      ⟨Nat.pos_of_mem_divisors hv,hne⟩)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Words D false))
  letI : Nonempty X := ⟨⟨g x₀,x₀,rfl⟩⟩
  have hc : 0 < Fintype.card X := Fintype.card_pos
  have hbudget := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (Real.log_le_log
      (show (0:ℝ) < Fintype.card X by positivity) (Nat.cast_le.mpr hcard))
      (by norm_num : (0:ℝ) ≤ 2)) hq
  obtain ⟨w,hw,hs,ht⟩ := exists_detect L hL
  have cover (x : X) (d : ℕ) (hne : x.val d ≠ 0) :
      d ∣ L ∧ d.divisors.card ≤ cap D := by
    obtain ⟨_,x,rfl⟩ := x
    have hi := info x d hne
    exact ⟨(Nat.mem_divisors.mp (mem_filter.mp hi.1).1).1,hi.2⟩
  obtain ⟨f,hf,hsep⟩ := Queries.separated_on L.divisors w
    (fun x : X => word id x.val) _ q hw.1 hs (Design.prob_le_one (cap_pos hd))
    (fun x y hxy => grid_prob hL w ht _ _ (fun d h => by
      by_cases hn : x.val d = 0
      · exact cover y d (fun h0 => h (hn.trans h0.symm))
      exact cover x d hn) (fun h => hxy (Subtype.ext h))) hbudget
  refine ⟨f,hf,?_⟩
  intro x y he
  by_contra hn
  obtain ⟨j,hj⟩ := hsep ⟨g x,x,rfl⟩ ⟨g y,y,rfl⟩
    (fun h => hn (congrArg Subtype.val h))
  apply hj
  change word id (cross L A B (coeff x)) (f j) = word id (cross L A B (coeff y)) (f j)
  rw [four_readings (hf j),four_readings (hf j),←eq_word x,←eq_word y]
  exact he j


/-- Direct application to the two distinct blocks of Section 12. -/
theorem disjoint_design {S P Q D q : ℕ} {B C : Finset ℕ}
    (hs : S ≠ 0) (hdis : Disjoint B C)
    (hB : ∀ p ∈ B, p.Prime ∧ P ≤ p) (hC : ∀ p ∈ C, p.Prime ∧ Q ≤ p)
    (hd : 0 < D) (hp : 0 < P) (hq' : 0 < Q)
    (hq : 2 * Real.log ((((D*cap D+1)*(2*(D*cap D)+1)) ^
      (D^2 * cap D^3 / (P*Q)^2) : ℕ) : ℝ) < (q:ℝ)*(1/(cap D:ℝ)^3)) :
    let m := ∏ p ∈ B, p
    let n := ∏ p ∈ C, p
    ∃ f : Fin q → ℕ, (∀ j, f j ∈ (S*m*n).divisors) ∧
      ∀ x y : Words D false, (∀ j, sample (S*m) (S*n) x.val (f j) =
        sample (S*m) (S*n) y.val (f j)) →
        cross (S*m*n) (S*m) (S*n) (coeff x) = cross (S*m*n) (S*m) (S*n) (coeff y) := by
  intro m n
  have hm : m ≠ 0 := prod_ne_zero_iff.mpr fun p h => (hB p h).1.ne_zero
  have hn : n ≠ 0 := prod_ne_zero_iff.mpr fun p h => (hC p h).1.ne_zero
  exact design (mul_ne_zero (mul_ne_zero hs hm) hn) hd (mul_pos hp hq')
    (pair_scale hdis hB hC) hq

end Observation.Projection
