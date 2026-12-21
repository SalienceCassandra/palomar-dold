module

public import Observation.Main
public import Observation.WeightedLower
public import Observation.WeightGrowth
public import Observation.WeightedGrowth
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section


/-! Uniform finite family estimates for arbitrary integer weights.
The class consists of words, not coefficient encodings. -/
namespace Observation.Universe
open Prefix Filter Finset
noncomputable section

def allowed (a : ℕ → ℕ) (D : ℕ) (pos : Bool) (b : ℕ → ℤ) : Prop :=
  if pos then Prefix.Positive a D b else Signed a D b
abbrev Words (a : ℕ → ℕ) (D : ℕ) (pos : Bool) :=
  {w : ℕ → ℤ // ∃ b, allowed a D pos b ∧ w = word a b}
def rate (α : ℝ) (pos : Bool) := if pos then 1/(α+1) else 2/(2*α+1)
def entropy (a : ℕ → ℕ) (D : ℕ) (pos : Bool) :=
  Real.log (Nat.card (Words a D pos))

variable {a : ℕ → ℕ} {D R T : ℕ} {pos : Bool}

def coeff (x : Words a D pos) := Classical.choose x.property
theorem admissible (x : Words a D pos) : allowed a D pos (coeff x) :=
  (Classical.choose_spec x.property).1
theorem signed (x : Words a D pos) : Signed a D (coeff x) := by
  have h := admissible x
  cases pos
  · exact h
  · exact h.1
theorem eq_word (x : Words a D pos) : x.val = word a (coeff x) :=
  (Classical.choose_spec x.property).2

theorem letter_bound (x : Words a D pos) (n : ℕ) : |x.val n| ≤ (D:ℤ) := by
  rw [eq_word x]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [word]
  · exact signed x _ hn

def letter (x : Words a D pos) (n : ℕ) : Fin (2*D+1) :=
  ⟨(x.val n + D).toNat, by have := abs_le.mp (letter_bound x n); omega⟩

theorem letter_eq (x y : Words a D pos) (n : ℕ) :
    letter x n = letter y n ↔ x.val n = y.val n := by
  have h1 := abs_le.mp (letter_bound x n)
  have h2 := abs_le.mp (letter_bound y n)
  rw [Fin.ext_iff]
  simp only [letter]
  omega

theorem coeff_inj (x y : Words a D pos)
    (h : ∀ d, 0 < d → coeff x d = coeff y d) : x = y := by
  apply Subtype.ext
  rw [eq_word x,eq_word y]
  funext n
  exact sum_congr rfl fun d hd => by rw [h d (Nat.pos_of_mem_divisors hd)]

theorem diff (x y : Words a D pos) (hne : x ≠ y) :
    ∃ i, 0 < i ∧ word a (coeff x) i ≠ word a (coeff y) i := by
  by_contra! h
  apply hne
  apply Subtype.ext
  rw [eq_word x,eq_word y]
  funext n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [word]
  · exact h n hn

instance inhabit (a : ℕ → ℕ) (D : ℕ) (pos : Bool) : Nonempty (Words a D pos) := by
  have h : Signed a D (fun _ => 0) := by intro n _; simp [word]
  refine ⟨⟨word a (fun _ => 0),fun _ => 0,?_,rfl⟩⟩
  cases pos
  · exact h
  · exact ⟨h,fun _ _ => le_rfl⟩

/-- Simultaneous bounds on the index, divisor count and unnormalized coefficient. -/
def Cover (a : ℕ → ℕ) (D R T : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → a d ≤ D * d.divisors.card →
    d ≤ R ∧ d.divisors.card ≤ T ∧ D*d.divisors.card ≤ R

def active (R : ℕ) (b : ℕ → ℤ) := (Icc 1 R).filter (fun i => b i ≠ 0)

theorem mem_active (hc : Cover a D R T) (x : Words a D pos) (i : ℕ) :
    i ∈ active R (coeff x) ↔ 0 < i ∧ coeff x i ≠ 0 := by
  constructor
  · intro hi
    exact ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  rintro ⟨hi,hne⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,(hc i hi (active_bound a D _ (signed x) i hi hne)).1⟩,hne⟩

theorem finite (ha : ∀ i, 0 < i → 0 < a i) (hc : Cover a D R T) (pos : Bool) :
    Finite (Words a D pos) := by
  refine Finite.of_injective (fun x : Words a D pos => fun i : Fin (R+1) => letter x i.val) ?_
  intro x y h
  refine coeff_inj x y (fun d hd => ?_)
  by_cases hr : d ≤ R
  · refine unique_expansion a ha _ _ d hd (fun i _ hi => ?_)
    have he := (letter_eq x y i).mp (congrFun h ⟨i,by omega⟩)
    rwa [eq_word x,eq_word y] at he
  have h0 : ∀ z : Words a D pos, coeff z d = 0 := by
    intro z
    by_contra hn
    exact hr (hc d hd (active_bound a D _ (signed z) d hd hn)).1
  rw [h0 x,h0 y]

def Fixed (a : ℕ → ℕ) (D : ℕ) (pos : Bool) (q : ℕ) : Prop :=
  ∃ f : Fin q → ℕ, (∀ j, 0 < f j) ∧ ∀ x y : Words a D pos, x ≠ y →
    ∃ j, x.val (f j) ≠ y.val (f j)

def Adaptive (a : ℕ → ℕ) (D : ℕ) (pos : Bool) (q : ℕ) : Prop :=
  ∃ t : Queries.Policy ℕ (Fin (2*D+1)) q,
    Function.Injective (fun x : Words a D pos => Queries.transcript letter 0 x t)

theorem fixed_adaptive {q : ℕ} (h : Fixed a D pos q) : Adaptive a D pos q := by
  obtain ⟨f,_,hf⟩ := h
  refine Queries.fixed_to_adaptive letter 0 f ?_
  intro x y hne
  obtain ⟨j,hj⟩ := hf x y hne
  exact ⟨j,mt (letter_eq x y _).mp hj⟩

theorem adaptive_cost [Finite (Words a D pos)] {q : ℕ}
    (hD : 1 ≤ D) (h : Adaptive a D pos q) :
    entropy a D pos / Real.log ((2*D+1:ℕ):ℝ) ≤ (q : ℝ) := by
  letI := Fintype.ofFinite (Words a D pos)
  obtain ⟨t,ht⟩ := h
  rw [entropy, Nat.card_eq_fintype_card]
  simpa only [Fintype.card_fin] using Queries.adaptive_log_bound letter 0 t ht
    (by rw [Fintype.card_fin]; omega)

theorem entropy_ge [Finite (Words a D pos)] {β : ℝ} (hD : 1 ≤ D)
    (h : ∃ F : Finset (ℕ → ℤ), (D : ℝ)^β ≤ Real.log F.card ∧
      ∀ w ∈ F, ∃ b, allowed a D pos b ∧ w = word a b) : (D : ℝ)^β ≤ entropy a D pos := by
  letI := Fintype.ofFinite (Words a D pos)
  obtain ⟨F,hf,hm⟩ := h
  have hp : (0:ℝ) < F.card := by
    by_contra! hle
    have hz := le_antisymm hle (Nat.cast_nonneg _)
    rw [hz,Real.log_zero] at hf
    have : 0 < (D:ℝ) := by exact_mod_cast hD
    exact (not_lt.mpr hf) (Real.rpow_pos_of_pos this _)
  let f : ↥F → Words a D pos := fun x => ⟨x.val, hm x.val x.property⟩
  have hi : Function.Injective f := fun x y he =>
    Subtype.ext (congrArg (fun z : Words a D pos => z.val) he)
  have hn := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe] at hn
  rw [entropy,Nat.card_eq_fintype_card]
  exact hf.trans (Real.log_le_log hp (by exact_mod_cast hn))

theorem count [Fintype (Words a D pos)] (ha : ∀ i, 0 < i → 0 < a i)
    (hc : Cover a D R T) (s : ℕ) (hs : ∀ x : Words a D pos, (active R (coeff x)).card ≤ s) :
    Fintype.card (Words a D pos) ≤ ((R+1)*(2*R+1))^s := by
  apply Queries.sparse_card_bound coeff _ _ _ coeff_inj
  intro x
  refine ⟨active R (coeff x),hs x,fun i hi hn => (mem_active hc x i).mpr ⟨hi,hn⟩,?_⟩
  intro i hi
  obtain ⟨hp,hne⟩ := (mem_active hc x i).mp hi
  obtain ⟨hr,_,hu⟩ := hc i hp (active_bound a D _ (signed x) i hp hne)
  have hh := coefficient_bound a D _ (signed x) i hp
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at hh
  exact ⟨hp,hr, ((le_mul_of_one_le_left (abs_nonneg (coeff x i))
    (show 1 ≤ (a i : ℤ) by exact_mod_cast ha i hp)).trans hh).trans (by exact_mod_cast hu)⟩

theorem upper_step (ha : ∀ i, 0 < i → 0 < a i) (hc : Cover a D R T) (ht : 0 < T)
    (s : ℕ) (hs : ∀ x : Words a D pos, (active R (coeff x)).card ≤ s) (B : ℝ)
    (hu : (2 * (s:ℝ) * Real.log (((R+1)*(2*R+1):ℕ):ℝ) + 1) * (T:ℝ)^3 + 1 ≤ B) :
    entropy a D pos ≤ B ∧ ∃ q : ℕ, (q:ℝ) ≤ B ∧ Fixed a D pos q := by
  letI := finite ha hc pos
  letI := Fintype.ofFinite (Words a D pos)
  have he : entropy a D pos ≤ (s:ℝ) * Real.log (((R+1)*(2*R+1):ℕ):ℝ) := by
    rw [entropy,Nat.card_eq_fintype_card,← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast count ha hc s hs)
  have hn : 0 ≤ entropy a D pos := by
    rw [entropy,Nat.card_eq_fintype_card]
    exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α:=Words a D pos))
  have hB : (2*entropy a D pos+1)*(T:ℝ)^3+1 ≤ B := by
    apply le_trans _ hu
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  obtain ⟨hK,q,hq,hq'⟩ := Family.integer_budget hn (by exact_mod_cast ht : 1 ≤ (T:ℝ)) hB
  rw [entropy,Nat.card_eq_fintype_card] at hq'
  have hcov : ∀ d : ℕ, 0 < d → a d ≤ D * d.divisors.card →
      d ∣ R.factorial ∧ d.divisors.card ≤ T :=
    fun d hp hd => ⟨Nat.dvd_factorial hp (hc d hp hd).1,(hc d hp hd).2.1⟩
  obtain ⟨f,hf,hsep⟩ := Design.weighted a ha hcov ht (Nat.factorial_ne_zero _) coeff
    (fun x : Words a D pos => signed x) diff hq'
  refine ⟨hK,q,hq,f,fun j => Nat.pos_of_mem_divisors (hf j),fun x y hne => ?_⟩
  rw [eq_word x,eq_word y]
  exact hsep x y hne

end
end Observation.Universe
