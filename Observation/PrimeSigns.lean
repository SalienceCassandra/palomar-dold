module

public import Observation.PrimeProduct
public import Observation.Signs
public import Observation.Prefix

@[expose] public section


/-!
# Finite signed families of infinite weighted divisor words
The number of tests for the sign bound is the number of subsets of the primes,
even though the resulting words are bounded at all positive integer arguments.
-/
namespace Observation.Signs

open Finset
open scoped Classical

variable {P : Finset ℕ} {r : ℕ}

/-- Indices for the independent signs. -/
abbrev Rows (P : Finset ℕ) (r : ℕ) := ↥(P.powersetCard r)

def index (t : Rows P r) : ℕ := ∏ p ∈ t.val, p

theorem row_prime (hp : ∀ p ∈ P, Nat.Prime p)
    (t : Rows P r) (p : ℕ) (h : p ∈ t.val) : Nat.Prime p :=
  hp p ((mem_powersetCard.mp t.property).1 h)

theorem index_pos (hp : ∀ p ∈ P, Nat.Prime p) (t : Rows P r) :
    0 < index t := Finset.prod_pos (fun p h => (row_prime hp t p h).pos)

theorem index_injective (hp : ∀ p ∈ P, Nat.Prime p) :
    Function.Injective (index (P := P) (r := r)) := by
  intro s t heq
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le
  · intro p h
    have hpd : p ∣ index s := Finset.dvd_prod_of_mem (fun x => x) h
    rw [heq] at hpd
    obtain ⟨q,hq,hdiv⟩ := ((row_prime hp s p h).dividesProduct
      (S := t.val) (fun x => x)).mp hpd
    rw [(Nat.prime_dvd_prime_iff_eq (row_prime hp s p h) (row_prime hp t q hq)).mp hdiv]
    exact hq
  · rw [(mem_powersetCard.mp s.property).2, (mem_powersetCard.mp t.property).2]

def patternMask (P : Finset ℕ) (n : ℕ) : ↥P.powerset :=
  ⟨P.filter (· ∣ n), mem_powerset.mpr (Finset.filter_subset _ _)⟩

theorem index_dvd (hp : ∀ p ∈ P, Nat.Prime p) (t : Rows P r) (n : ℕ) :
    index t ∣ n ↔ t.val ⊆ (patternMask P n).val := by
  constructor
  · intro h p hpt
    exact mem_filter.mpr ⟨(mem_powersetCard.mp t.property).1 hpt,
      dvd_trans (Finset.dvd_prod_of_mem (fun x => x) hpt) h⟩
  · intro h
    exact Finset.prod_primes_dvd n (fun p hpt => (row_prime hp t p hpt).prime)
      (fun _ hpt => (mem_filter.mp (h hpt)).2)

def coeff (ε : Rows P r → Bool) (d : ℕ) : ℤ :=
  ∑ t, if index t = d then (if ε t then (1 : ℤ) else -1) else 0

theorem coeff_index (hp : ∀ p ∈ P, Nat.Prime p) (ε : Rows P r → Bool)
    (s : Rows P r) : coeff ε (index s) = (if ε s then 1 else -1) := by
  simp [coeff, (index_injective hp).eq_iff]

theorem sign_word_injective (a : ℕ → ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : ∀ d, 0 < d → 0 < a d) :
    Function.Injective (fun ε : Rows P r → Bool => Prefix.word a (coeff ε)) := by
  intro ε δ h
  funext t
  have hh := Prefix.unique_expansion a ha (coeff ε) (coeff δ) (index t)
    (index_pos hp t) (fun j _ _ => congrFun h j)
  rw [coeff_index hp, coeff_index hp] at hh
  cases h₁ : ε t <;> cases h₂ : δ t <;> simp_all only [Bool.false_eq_true, ite_false,
    ite_true] <;> omega

noncomputable def entries (a : ℕ → ℕ) (mask : ↥P.powerset) (t : Rows P r) : ℝ :=
  if t.val ⊆ mask.val then (a (index t) : ℝ) else 0

theorem eval_mask (a : ℕ → ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (ε : Rows P r → Bool) (n : ℕ) (hn : 0 < n) :
    (Prefix.word a (coeff ε) n : ℝ) = linear (entries a (patternMask P n)) ε := by
  unfold Prefix.word coeff linear
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hsum :
      (∑ d ∈ n.divisors, (a d : ℤ) *
        (if index t = d then (if ε t then (1 : ℤ) else -1) else 0)) =
      if index t ∈ n.divisors then (a (index t) : ℤ) *
        (if ε t then 1 else -1) else 0 := by
    simp_rw [mul_ite, mul_zero]
    exact Finset.sum_ite_eq _ _ (fun d => if ε t then (a d : ℤ) * 1 else (a d : ℤ) * -1)
  simp only [hsum, Nat.mem_divisors, and_iff_left hn.ne', index_dvd hp]
  unfold entries
  split_ifs <;> simp

theorem exp_budget {M m D W : ℕ} (hM : 0 < M) (hW : 0 < W)
    (hB : (m + 2) * (2 * (M * W^2)) ≤ D^2) :
    4 * (2 : ℝ)^m ≤ Real.exp ((D : ℝ)^2 / (2 * (M * (W : ℝ)^2))) := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ = (2 : ℝ)^(m+2) := by rw [pow_add]; ring
    _ ≤ (Real.exp 1)^(m+2) := pow_le_pow_left₀ (by norm_num) h _
    _ = Real.exp (((m+2 : ℕ) : ℝ) * 1) := (Real.exp_natCast_mul _ _).symm
    _ ≤ _ := by
      rw [Real.exp_le_exp, mul_one, le_div_iff₀ (by positivity)]
      exact_mod_cast hB

/-- Uniform signed family. The budget condition is purely integral. -/
theorem prime_family (a : ℕ → ℕ) (D W : ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hr : r ≤ P.card) (ha : ∀ d, 0 < d → 0 < a d) (hW : 0 < W)
    (hweight : ∀ t : Rows P r, a (index t) ≤ W)
    (hB : (P.card + 2) * (2 * (P.card.choose r * W^2)) ≤ D^2) :
    ∃ F : Finset (ℕ → ℤ), 2^(P.card.choose r) ≤ 2 * F.card ∧
      ∀ w ∈ F, ∃ b, Prefix.Signed a D b ∧ w = Prefix.word a b := by
  have hM : Fintype.card (Rows P r) = P.card.choose r := by
    unfold Rows; rw [Fintype.card_coe, Finset.card_powersetCard]
  have hJ : Fintype.card ↥P.powerset = 2^P.card := by
    rw [Fintype.card_coe, Finset.card_powerset]
  have hE : ∀ j (t : Rows P r), |entries a j t| ≤ (W : ℝ) := by
    intro j t
    unfold entries
    split
    · rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hweight t
    · simp
  have hpos : 0 < P.card.choose r := Nat.choose_pos hr
  obtain ⟨G, hcard, hb⟩ := many_signs _ (D : ℝ) W hE (by positivity)
    (by rw [hM]; positivity) (by
      rw [hM, hJ]
      push_cast
      exact exp_budget hpos hW hB)
  refine ⟨G.image (fun ε => Prefix.word a (coeff ε)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (sign_word_injective a hp ha)]
    rwa [hM] at hcard
  · intro w hw
    obtain ⟨ε,hε,rfl⟩ := Finset.mem_image.mp hw
    refine ⟨coeff ε, ?_, rfl⟩
    intro n hn
    have h := hb ε hε (patternMask P n)
    rw [← eval_mask a hp ε n hn] at h
    exact_mod_cast h

/-- In the ordinary Dold class one may take W = z^r for primes at most z. -/
theorem dold_family (D z : ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hr : r ≤ P.card) (hz : 0 < z) (hpz : ∀ p ∈ P, p ≤ z)
    (hB : (P.card + 2) * (2 * (P.card.choose r * (z^r)^2)) ≤ D^2) :
    ∃ F : Finset (ℕ → ℤ), 2^(P.card.choose r) ≤ 2 * F.card ∧
      ∀ w ∈ F, ∃ b, Prefix.Signed id D b ∧ w = Prefix.word id b := by
  refine prime_family id D (z^r) hp hr (fun _ hd => hd) (pow_pos hz _) ?_ hB
  intro t
  calc
    _ ≤ ∏ _ ∈ t.val, z := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun p hpt => hpz p ((mem_powersetCard.mp t.property).1 hpt))
    _ = _ := by rw [Finset.prod_const, (mem_powersetCard.mp t.property).2]

end Observation.Signs
