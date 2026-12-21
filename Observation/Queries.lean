module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
# Observation designs and adaptive query trees

A finite law need not be uniform or rational. The product moment is calculated by
finite sums only. The same calculation with penalty zero gives an exact separating
design, and with penalty one half gives a positive Hamming margin. The leaf bound
permits early stopping and arbitrary dependence on the answer prefix.
-/

noncomputable section

namespace Observation.Queries

open Finset
open scoped Classical

universe u v
variable {I : Type u} {A : Type v} {X T P : Type*} {q : ℕ}

/-- A deterministic adaptive query tree of depth at most the index. -/
inductive Policy (I : Type u) (A : Type v) : ℕ → Type (max u v) where
  | stop (q : ℕ) : Policy I A q
  | ask {q : ℕ} (i : I) (next : A → Policy I A q) : Policy I A (q+1)

/-- Record the path of answers, padding an early stop with a fixed answer. -/
def transcript (o : X → I → A) (pad : A) (x : X) :
    {q : ℕ} → Policy I A q → Fin q → A
  | _, .stop _ => fun _ => pad
  | _, .ask i next => Fin.cons (o x i) (transcript o pad x (next (o x i)))

/-- A fixed list is an adaptive tree ignoring every previous answer. -/
def fixed (A : Type v) : {q : ℕ} → (Fin q → I) → Policy I A q
  | 0, _ => .stop 0
  | _ + 1, f => .ask (f 0) (fun _ => fixed A (Fin.tail f))

theorem transcript_fixed (o : X → I → A) (pad : A) (x : X) (f : Fin q → I) :
    transcript o pad x (fixed A f) = fun k => o x (f k) := by
  induction q with
  | zero => funext j; exact Fin.elim0 j
  | succ n ih =>
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [fixed, transcript]
    · simp [fixed, transcript, ih, Fin.tail]

/-- Existence of a fixed design implies adaptive feasibility at the same depth. -/
theorem fixed_to_adaptive (o : X → I → A) (pad : A) (f : Fin q → I)
    (h : ∀ x y, x ≠ y → ∃ k, o x (f k) ≠ o y (f k)) :
    ∃ t : Policy I A q, Function.Injective (fun x => transcript o pad x t) := by
  refine ⟨fixed A f, ?_⟩
  intro x y he
  by_contra hn
  obtain ⟨k, hk⟩ := h x y hn
  apply hk
  simpa only [transcript_fixed] using congrFun he k

theorem adaptive_card_bound [Fintype X] [Fintype A] (o : X → I → A) (pad : A)
    (t : Policy I A q) (h : Function.Injective (fun x => transcript o pad x t)) :
    Fintype.card X ≤ Fintype.card A ^ q := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective _ h

theorem adaptive_log_bound [Fintype X] [Nonempty X] [Fintype A]
    (o : X → I → A) (pad : A) (t : Policy I A q)
    (h : Function.Injective (fun x => transcript o pad x t))
    (ha : 1 < Fintype.card A) :
    Real.log (Fintype.card X) / Real.log (Fintype.card A) ≤ (q : ℝ) := by
  have H := adaptive_card_bound o pad t h
  have hlog := Real.log_le_log (by exact_mod_cast Fintype.card_pos (α := X) :
      (0 : ℝ) < Fintype.card X)
    (show (Fintype.card X : ℝ) ≤ (Fintype.card A : ℝ)^q by exact_mod_cast H)
  rw [Real.log_pow] at hlog
  exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast ha :
    (1 : ℝ) < Fintype.card A))).2 hlog

variable [Fintype I]

/-- A normalized distribution on the allowed indices. -/
structure Law (I : Type u) [Fintype I] where
  mass : I → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

def prob (w : Law I) (E : I → Prop) : ℝ := ∑ i, if E i then w.mass i else 0

def hits (E : I → Prop) (f : Fin q → I) : ℕ := (univ.filter fun j => E (f j)).card

def weight (w : Law I) (f : Fin q → I) : ℝ := ∏ j, w.mass (f j)

theorem weight_nonneg (w : Law I) (f : Fin q → I) : 0 ≤ weight w f :=
  Finset.prod_nonneg fun _ _ => w.nonneg _

theorem weight_total (w : Law I) (q : ℕ) : ∑ f : Fin q → I, weight w f = 1 := by
  unfold weight
  rw [← Fintype.sum_pow, w.total, one_pow]

/-- Exact generating function of the number of hits under the product law. -/
theorem product_moment (w : Law I) (E : I → Prop) (r : ℝ) (q : ℕ) :
    ∑ f : Fin q → I, weight w f * r ^ hits E f =
      (1 - (1-r) * prob w E) ^ q := by
  have hs : 1 - (1-r) * prob w E =
      ∑ i, w.mass i * (if E i then r else 1) := by
    unfold prob
    rw [Finset.mul_sum, ← w.total, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : E i <;> simp [h, w.total]
    ring
  rw [hs, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]
  unfold weight hits
  rw [← Finset.prod_const, Finset.prod_filter]

theorem prob_le_one (w : Law I) (E : I → Prop) : prob w E ≤ 1 := by
  unfold prob
  rw [← w.total]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  · exact w.nonneg i

theorem moment_le (w : Law I) (E : I → Prop) (r δ : ℝ) (q : ℕ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (h : δ ≤ prob w E) :
    ∑ f : Fin q → I, weight w f * r ^ hits E f ≤
      Real.exp ((q : ℝ) * (-(1-r)*δ)) := by
  rw [product_moment, Real.exp_natCast_mul]
  apply pow_le_pow_left₀
  · nlinarith [mul_le_mul_of_nonneg_left (prob_le_one w E) (sub_nonneg.mpr hr')]
  · exact le_trans (by linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr')])
      (Real.add_one_le_exp _)



section Design

variable [Fintype P]

/-- The union bound in moment form. The proof works for an arbitrary finite
family of events without uniformity or independence assumptions across events. -/
theorem exists_moment_design (w : Law I) (E : P → I → Prop) (r δ t : ℝ) (q : ℕ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (h : ∀ p, δ ≤ prob w (E p))
    (budget : (Fintype.card P : ℝ) * Real.exp ((q : ℝ) * (-(1-r)*δ)) < t) :
    ∃ f : Fin q → I, ∀ p, r ^ hits (E p) f < t := by
  have H : (∑ f : Fin q → I, weight w f * ∑ p, r ^ hits (E p) f) < t := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hb := Finset.sum_le_sum
      (s := Finset.univ) (fun p _ => moment_le w (E p) r δ q hr hr' (h p))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
    exact hb.trans_lt budget
  by_contra! hh
  have hl : ∀ f : Fin q → I, t ≤ ∑ p, r ^ hits (E p) f := by
    intro f
    obtain ⟨p, hp⟩ := hh f
    exact hp.trans (Finset.single_le_sum (f := fun p => r ^ hits (E p) f)
      (fun _ _ => pow_nonneg hr _) (Finset.mem_univ p))
  apply not_le.mpr H
  calc
    t = ∑ f : Fin q → I, weight w f * t := by
      rw [← Finset.sum_mul, weight_total, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hl f) (weight_nonneg w f)

/-- Any integer budget with q δ > log |P| suffices for a hitting list. -/
theorem exists_hitting_list (w : Law I) (E : P → I → Prop) (δ : ℝ) (q : ℕ)
    (h : ∀ p, δ ≤ prob w (E p)) (budget : Real.log (Fintype.card P) < q*δ) :
    ∃ f : Fin q → I, ∀ p, ∃ j, E p (f j) := by
  have aux : (Fintype.card P : ℝ) * Real.exp ((q : ℝ) * (-(1-0)*δ)) < 1 := by
    by_cases H : Fintype.card P = 0
    · simp [H]
    have hpos : (0 : ℝ) < Fintype.card P := by exact_mod_cast Nat.pos_of_ne_zero H
    calc
      _ = Real.exp (Real.log (Fintype.card P) + q * (-(1-0)*δ)) := by
        rw [Real.exp_add, Real.exp_log hpos]
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨f,hf⟩ := exists_moment_design w E 0 δ 1 q le_rfl zero_le_one h aux
  refine ⟨f, fun p => ?_⟩
  by_contra! hn
  have hz : hits (E p) f = 0 := by simp [hits, hn]
  have hfalse := hf p
  rw [hz, pow_zero] at hfalse
  exact (lt_irrefl _ hfalse)


private theorem exp_neg_three_quarters : Real.exp (-(3/4)) ≤ 1/2 := by
  rw [Real.exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  calc
    (2 : ℝ) ≤ (3/32+1)^8 := by norm_num
    _ ≤ (Real.exp (3/32))^8 :=
      pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
    _ = Real.exp (3/4) := by rw [← Real.exp_natCast_mul]; norm_num

/-- A single list hits every event strictly more than half as often as the
common lower probability times the list length. -/
theorem exists_robust_list (w : Law I) (E : P → I → Prop) (δ : ℝ) (q : ℕ)
    (h : ∀ p, δ ≤ prob w (E p)) (budget : 8 * Real.log (Fintype.card P) < q*δ) :
    ∃ f : Fin q → I, ∀ p, q * δ / 2 < (hits (E p) f : ℝ) := by
  let t := Real.exp (-(3/8) * q * δ)
  have aux : (Fintype.card P : ℝ) * Real.exp ((q : ℝ) * (-(1-1/2)*δ)) < t := by
    by_cases H : Fintype.card P = 0
    · rw [H, Nat.cast_zero, zero_mul]
      exact Real.exp_pos _
    have hpos : (0 : ℝ) < Fintype.card P := by exact_mod_cast Nat.pos_of_ne_zero H
    calc
      _ = Real.exp (Real.log (Fintype.card P) + q * (-(1-1/2)*δ)) := by
        rw [Real.exp_add, Real.exp_log hpos]
      _ < t := Real.exp_lt_exp.mpr (by linarith)
  obtain ⟨f,hf⟩ := exists_moment_design w E (1/2) δ t q (by norm_num) (by norm_num) h aux
  refine ⟨f, fun p => ?_⟩
  have hx : Real.exp ((hits (E p) f : ℝ) * (-(3/4))) < t := by
    rw [Real.exp_natCast_mul]
    exact lt_of_le_of_lt
      (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three_quarters _) (hf p)
  have := Real.exp_lt_exp.mp hx
  linarith

end Design


section Sparse

/-- Padded table representation. Index zero is reserved for unused rows. -/
private theorem table_exists (b : ℕ → ℤ) (R A s : ℕ)
    (hs : ∃ S : Finset ℕ, S.card ≤ s ∧ (∀ d, 0 < d → b d ≠ 0 → d ∈ S) ∧
      (∀ d ∈ S, 0 < d ∧ d ≤ R ∧ |b d| ≤ (A : ℤ))) :
    ∃ f : Fin s → Fin (R+1) × Fin (2*A+1),
      (∀ d, 0 < d → b d ≠ 0 → ∃ j, (f j).1.val = d) ∧
      (∀ j, 0 < (f j).1.val → ((f j).2.val : ℤ) - (A : ℤ) = b (f j).1.val) := by
  obtain ⟨S,hcard,hcover,hbd⟩ := hs
  obtain ⟨i⟩ : Nonempty (↥S ↪ Fin s) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  let val : ↥S → Fin (R+1) × Fin (2*A+1) := fun d =>
    (⟨d.val, Nat.lt_succ_of_le (hbd _ d.property).2.1⟩,
     ⟨(b d.val + (A : ℤ)).toNat, by
        have := (abs_le.mp (hbd _ d.property).2.2).2
        omega⟩)
  let pad : Fin s → Fin (R+1) × Fin (2*A+1) := fun _ => (0,0)
  refine ⟨Function.extend i val pad, ?_, ?_⟩
  · intro d hd hb
    let e : ↥S := ⟨d, hcover d hd hb⟩
    refine ⟨i e, ?_⟩
    rw [i.injective.extend_apply]
  · intro j
    by_cases h : ∃ e, i e = j
    · obtain ⟨e, rfl⟩ := h
      rw [i.injective.extend_apply]
      intro _
      change ((b e.val + (A : ℤ)).toNat : ℤ) - (A : ℤ) = b e.val
      have := (abs_le.mp (hbd _ e.property).2.2).1
      omega
    · rw [Function.extend_apply' _ _ _ h]
      intro hf
      exact False.elim (Nat.lt_irrefl 0 hf)

/-- A finite family with at most s active indices per object, index bound R
and integer coefficient magnitude at most A has a bounded number of members. -/
theorem sparse_card_bound [Fintype X] (b : X → ℕ → ℤ) (R A s : ℕ)
    (hinj : ∀ x y, (∀ d, 0 < d → b x d = b y d) → x=y)
    (hs : ∀ x, ∃ S : Finset ℕ, S.card ≤ s ∧ (∀ d, 0 < d → b x d ≠ 0 → d ∈ S) ∧
      (∀ d ∈ S, 0 < d ∧ d ≤ R ∧ |b x d| ≤ (A : ℤ))) :
    Fintype.card X ≤ ((R+1)*(2*A+1))^s := by
  choose f hcover hval using fun x => table_exists (b x) R A s (hs x)
  have agree (x y : X) (he : f x = f y) (d : ℕ) (hd : 0 < d) (hb : b x d ≠ 0) :
      b x d = b y d := by
    obtain ⟨j,hj⟩ := hcover x d hd hb
    have hx := hval x j (hj.symm ▸ hd)
    rw [hj] at hx
    have hy := hval y j
    rw [← he, hj] at hy
    exact hx.symm.trans (hy hd)
  have hf : Function.Injective f := by
    intro x y he
    apply hinj
    intro d hd
    by_cases h : b x d = 0
    · by_cases k : b y d = 0
      · exact h.trans k.symm
      · exact (agree y x he.symm d hd k).symm
    · exact agree x y he d hd h
  simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

end Sparse


section Pairs

variable {J : Type*} [Fintype X] [DecidableEq A]

private def lawOn (S : Finset J) (w : J → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : (∑ i ∈ S, w i)=1) :
    Law ↥S where
  mass j := w j.val
  nonneg j := h0 j.val
  total := (Finset.sum_attach S w).trans h1

omit [Fintype X] in
private theorem pair_prob (S : Finset J) (w : J → ℝ) (o : X → J → A) (δ : ℝ)
    (h0 : ∀ i, 0 ≤ w i) (h1 : (∑ i ∈ S, w i)=1) (hδ : δ ≤ 1)
    (h : ∀ x y, x ≠ y → δ ≤ ∑ i ∈ S, if o x i ≠ o y i then w i else (0:ℝ)) (p : X × X) :
    δ ≤ prob (lawOn S w h0 h1) (fun j => p.1 = p.2 ∨ o p.1 j ≠ o p.2 j) := by
  rcases p with ⟨x,y⟩
  by_cases he : x = y
  · simp only [prob, he, true_or, ite_true, (lawOn S w h0 h1).total]; exact hδ
  · have H := h x y he
    rw [← Finset.sum_attach] at H
    simpa [prob, he, lawOn, Finset.univ_eq_attach] using H

private theorem log_pairs (X : Type*) [Fintype X] :
    Real.log (Fintype.card (X × X)) = 2 * Real.log (Fintype.card X) := by
  rw [Fintype.card_prod, ← sq, Nat.cast_pow, Real.log_pow]
  norm_num

/-- A fixed list with all queries in S distinguishes every pair. -/
theorem separated_on (S : Finset J) (w : J → ℝ) (o : X → J → A) (δ : ℝ) (q : ℕ)
    (h0 : ∀ i, 0 ≤ w i) (h1 : (∑ i ∈ S, w i)=1) (hδ : δ ≤ 1)
    (h : ∀ x y, x ≠ y → δ ≤ ∑ i ∈ S, if o x i ≠ o y i then w i else (0:ℝ))
    (budget : 2*Real.log (Fintype.card X) < q*δ) :
    ∃ f : Fin q → J, (∀ j, f j ∈ S) ∧ ∀ x y, x ≠ y → ∃ j, o x (f j) ≠ o y (f j) := by
  obtain ⟨f,hf⟩ := exists_hitting_list (lawOn S w h0 h1) _ δ q
    (pair_prob S w o δ h0 h1 hδ h) (by rwa [log_pairs])
  refine ⟨fun j => f j, fun j => (f j).property, ?_⟩
  intro x y hxy
  obtain ⟨j,hj⟩ := hf (x,y)
  exact ⟨j, hj.resolve_left hxy⟩

/-- Robust distances, directly on a finite allowable set of query indices. -/
theorem robust_on (S : Finset J) (w : J → ℝ) (o : X → J → A) (δ : ℝ) (q : ℕ)
    (h0 : ∀ i, 0 ≤ w i) (h1 : (∑ i ∈ S, w i)=1) (hδ : δ ≤ 1)
    (h : ∀ x y, x ≠ y → δ ≤ ∑ i ∈ S, if o x i ≠ o y i then w i else (0:ℝ))
    (budget : 8*(2*Real.log (Fintype.card X)) < q*δ) :
    ∃ f : Fin q → J, (∀ j, f j ∈ S) ∧ ∀ x y, x ≠ y →
       q*δ/2 < ((univ.filter fun j => o x (f j) ≠ o y (f j)).card : ℝ) := by
  obtain ⟨f,hf⟩ := exists_robust_list (lawOn S w h0 h1) _ δ q
    (pair_prob S w o δ h0 h1 hδ h) (by rwa [log_pairs])
  refine ⟨fun j => f j, fun j => (f j).property, ?_⟩
  intro x y hxy
  simpa [hits, hxy] using hf (x,y)

end Pairs

end Observation.Queries
