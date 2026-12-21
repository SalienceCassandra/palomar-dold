module

public import Observation.Sparse
public import Observation.Queries
public import Mathlib.Tactic.Positivity

@[expose] public section


/-! All infinite ordinary Dold words, with an option for nonnegative coefficients.
The value at zero is fixed by the empty sum. No support bound is postulated. -/
namespace Observation.Family
open Prefix Sparse Finset
noncomputable section

def allowed (D : ℕ) (pos : Bool) (b : ℕ → ℤ) : Prop :=
  if pos then Positive id D b else Signed id D b

abbrev Words (D : ℕ) (pos : Bool) := { w : ℕ → ℤ // ∃ b, allowed D pos b ∧ w = word id b }
variable {D : ℕ} {pos : Bool}

def coeff (x : Words D pos) := Classical.choose x.property

theorem admissible (x : Words D pos) : allowed D pos (coeff x) :=
  (Classical.choose_spec x.property).1

theorem signed (x : Words D pos) : Signed id D (coeff x) := by
  have h := admissible x
  cases pos
  · exact h
  · exact h.1

theorem eq_word (x : Words D pos) : x.val = word id (coeff x) :=
  (Classical.choose_spec x.property).2

theorem value_bound (x : Words D pos) (n : ℕ) : |x.val n| ≤ (D : ℤ) := by
  rw [eq_word x]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [word]
  · exact signed x _ hn

def letter (x : Words D pos) (n : ℕ) : Fin (2*D+1) :=
  ⟨(x.val n + D).toNat, by have := abs_le.mp (value_bound x n); omega⟩

theorem letter_eq (x y : Words D pos) (n : ℕ) :
    letter x n = letter y n ↔ x.val n = y.val n := by
  have h1 := abs_le.mp (value_bound x n)
  have h2 := abs_le.mp (value_bound y n)
  rw [Fin.ext_iff]
  simp only [letter]
  omega

theorem prefix_inj :
    Function.Injective (fun x : Words D pos => fun i : Fin (2*D) => letter x (i.val+1)) := by
  intro x y h
  apply Subtype.ext
  rw [eq_word x,eq_word y]
  funext n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [word]
  refine (signed_iff id (fun _ hi => hi) rfl D (2*D)).mpr (fun _ _ hi => hi)
    _ _ (signed x) (signed y) ?_ n hn
  intro i hi hle
  have hh := (letter_eq x y _).mp (congrFun h ⟨i-1,by omega⟩)
  simpa [eq_word x,eq_word y,Nat.sub_add_cancel hi] using hh

noncomputable instance instWords (D : ℕ) (pos : Bool) : Fintype (Words D pos) :=
  Fintype.ofInjective _ prefix_inj

instance wordsNonempty (D : ℕ) (pos : Bool) : Nonempty (Words D pos) := by
  have h : Signed id D (fun _ => 0) := by intro n _; simp [word]
  exact ⟨⟨_, funWitness h⟩⟩
where
  funWitness (h : Signed id D (fun _ => 0)) :
      ∃ b, allowed D pos b ∧ word id (fun _ => 0) = word id b := by
    refine ⟨_, ?_, rfl⟩
    cases pos
    · exact h
    · exact ⟨h,fun _ _ => le_rfl⟩

theorem exists_difference (x y : Words D pos) (hne : x ≠ y) :
    ∃ i, 0 < i ∧ word id (coeff x) i ≠ word id (coeff y) i := by
  by_contra! h
  apply hne
  apply Subtype.ext
  rw [eq_word x,eq_word y]
  funext n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [word]
  · exact h n hn

def sparsity (D : ℕ) (pos : Bool) : ℕ :=
  univ.sup fun x : Words D pos => (support D (coeff x)).card

theorem count (D : ℕ) (pos : Bool) :
    Fintype.card (Words D pos) ≤ ((D*cap D + 1)*(2*(D*cap D)+1))^(sparsity D pos) := by
  refine Queries.sparse_card_bound coeff _ _ _ ?_ ?_
  · intro x y h
    apply Subtype.ext
    rw [eq_word x,eq_word y]
    funext n
    exact sum_congr rfl fun d hd => by rw [h d (Nat.pos_of_mem_divisors hd)]
  intro x
  refine ⟨support D (coeff x), le_sup (f:=fun y : Words D pos =>
    (support D (coeff y)).card) (mem_univ x), ?_, small_coeff (signed x)⟩
  exact fun d hd hn => (mem_support (signed x) _).mpr ⟨hd,hn⟩

theorem signed_sparsity (D : ℕ) : sparsity D false ^ 3 ≤ 8*D^2*cap D^5 := by
  obtain ⟨x,_,he⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun x : Words D false => (support D (coeff x)).card)
  rw [sparsity,he]
  exact signed_cube (signed x)

theorem positive_sparsity (D : ℕ) : sparsity D true ^ 2 ≤ 4*D := by
  obtain ⟨x,_,he⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun x : Words D true => (support D (coeff x)).card)
  rw [sparsity,he]
  exact positive_square (show Positive id D (coeff x) from admissible x)

def entropy (D : ℕ) (pos : Bool) := Real.log (Fintype.card (Words D pos))

def bound (D : ℕ) (pos : Bool) : ℝ :=
  (sparsity D pos : ℝ) * Real.log (((D*cap D+1)*(2*(D*cap D)+1):ℕ):ℝ)

theorem entropy_le (D : ℕ) (pos : Bool) : entropy D pos ≤ bound D pos := by
  unfold entropy bound
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast count D pos)

theorem entropy_nonneg (D : ℕ) (pos : Bool) : 0 ≤ entropy D pos :=
  Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α:=Words D pos))

/-- Feasibility of a fixed, positive-index design with q observations. -/
def Fixed (D : ℕ) (pos : Bool) (q : ℕ) : Prop :=
  ∃ f : Fin q → ℕ, (∀ j, 0 < f j) ∧ ∀ x y : Words D pos, x ≠ y →
    ∃ j, x.val (f j) ≠ y.val (f j)

/-- Adaptive trees may stop early and can even ask the constant coordinate zero. -/
def Adaptive (D : ℕ) (pos : Bool) (q : ℕ) : Prop :=
  ∃ t : Queries.Policy ℕ (Fin (2*D+1)) q,
    Function.Injective (fun x : Words D pos => Queries.transcript letter 0 x t)

theorem fixed_adaptive {q : ℕ} (h : Fixed D pos q) : Adaptive D pos q := by
  obtain ⟨f,_,hf⟩ := h
  refine Queries.fixed_to_adaptive letter 0 f ?_
  intro x y hne
  obtain ⟨j,hj⟩ := hf x y hne
  exact ⟨j,mt (letter_eq x y _).mp hj⟩

theorem adaptive_cost {q : ℕ} (hD : 1 ≤ D) (h : Adaptive D pos q) :
    entropy D pos / Real.log ((2*D+1:ℕ):ℝ) ≤ (q : ℝ) := by
  obtain ⟨t,ht⟩ := h
  simpa only [entropy, Fintype.card_fin] using Queries.adaptive_log_bound letter 0 t ht
    (by rw [Fintype.card_fin]; omega)

end
end Observation.Family
