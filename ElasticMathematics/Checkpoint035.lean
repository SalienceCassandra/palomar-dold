module

public import Mathlib.Tactic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


/-! Checkpoint 035: bounded ghost identification and sharp residue rigidity.
The integral ghost expansion is the starting model; the separate Dwork equivalence
and complete-period Fourier theorem are not claimed by this file. -/
namespace ElasticMathematics.Checkpoint035
open scoped BigOperators

def ghost (a : ℕ → ℤ) (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ) * a d

/-- Once all proper positive divisor coefficients coincide, only the leading
diagonal term can distinguish the two ghost values. -/
theorem leading_difference (a b : ℕ → ℤ) (n : ℕ) (hn : 0 < n)
    (h : ∀ d, 0 < d → d < n → a d = b d) :
    ghost a n - ghost b n = (n : ℤ) * (a n - b n) := by
  have hm : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩
  unfold ghost
  rw [← Finset.sum_erase_add _ _ hm, ← Finset.sum_erase_add _ _ hm]
  have he : ∑ d ∈ n.divisors.erase n, (d : ℤ) * a d =
      ∑ d ∈ n.divisors.erase n, (d : ℤ) * b d := by
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hdn, hd'⟩ := Finset.mem_erase.mp hd
    have hv := (Nat.mem_divisors.mp hd').1
    have hdpos := Nat.pos_of_dvd_of_pos hv hn
    have hdle := Nat.le_of_dvd hn hv
    rw [h d hdpos (lt_of_le_of_ne hdle hdn)]
  rw [he]
  ring

/-- Two integers in the amplitude window cannot differ by a nonzero multiple
of a modulus larger than twice the amplitude. -/
theorem unique_bounded_residue (D m x y : ℤ) (hm : 2*D < m)
    (hx : |x| ≤ D) (hy : |y| ≤ D) (hd : m ∣ x-y) :
    x = y := by
  obtain ⟨c,hc⟩ := hd
  have hD : 0 ≤ D := (abs_nonneg x).trans hx
  have hm0 : 0 < m := by omega
  by_contra hne
  have hcn : c ≠ 0 := by
    intro h0
    rw [h0,mul_zero,sub_eq_zero] at hc
    exact hne hc
  have hc1 : 1 ≤ |c| := by
    rcases abs_cases c with ⟨hh,hh'⟩ | ⟨hh,hh'⟩ <;> omega
  have hb : |x-y| ≤ 2*D := by
    have ht := abs_sub x y
    omega
  rw [hc, abs_mul, abs_of_pos hm0] at hb
  have hp := mul_le_mul_of_nonneg_left hc1 hm0.le
  rw [mul_one] at hp
  omega

/-- The first 2D values uniquely determine every positive-index coefficient
of an infinite, integral, amplitude-bounded ghost expansion. -/
theorem bounded_prefix_identifies (D : ℕ) (a b : ℕ → ℤ)
    (ha : ∀ n, 0<n → |ghost a n| ≤ (D:ℤ))
    (hb : ∀ n, 0<n → |ghost b n| ≤ (D:ℤ))
    (hp : ∀ n, 0<n → n ≤ 2*D → ghost a n = ghost b n) :
    ∀ n, 0<n → a n = b n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hl := leading_difference a b n hn (fun d hd hdn => ih d hdn hd)
    have hv : ghost a n = ghost b n := by
      by_cases h : n ≤ 2*D
      · exact hp n hn h
      · apply unique_bounded_residue (D:ℤ) (n:ℤ) _ _ (by omega) (ha n hn) (hb n hn)
        exact ⟨a n - b n, hl⟩
    rw [hv, sub_self] at hl
    have hnz : (n:ℤ) ≠ 0 := by omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp hl.symm).resolve_left hnz)

theorem bounded_prefix_values (D : ℕ) (a b : ℕ → ℤ)
    (ha : ∀ n, 0<n → |ghost a n| ≤ (D:ℤ))
    (hb : ∀ n, 0<n → |ghost b n| ≤ (D:ℤ))
    (hp : ∀ n, 0<n → n ≤ 2*D → ghost a n = ghost b n) :
    ∀ n, 0<n → ghost a n = ghost b n := by
  intro n hn
  unfold ghost
  apply Finset.sum_congr rfl
  intro d hd
  rw [bounded_prefix_identifies D a b ha hb hp d
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn)]

def delta (d : ℕ) (v : ℤ) : ℕ → ℤ := fun i => if i=d then v else 0

theorem ghost_delta (d : ℕ) (v : ℤ) (n : ℕ) (hn : 0<n) :
    ghost (delta d v) n = if d ∣ n then (d:ℤ)*v else 0 := by
  classical
  unfold ghost delta
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
  simp [Nat.mem_divisors, hn.ne']

theorem ghost_add (a b : ℕ → ℤ) (n : ℕ) :
    ghost (a+b) n = ghost a n + ghost b n := by
  unfold ghost
  simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Sharpness: two bounded expansions agree at all earlier positive positions,
but not at index 2D. -/
theorem prefix_sharp (D : ℕ) (hD : 0<D) :
    ∃ a b : ℕ → ℤ,
      (∀ n, 0<n → |ghost a n| ≤ (D:ℤ)) ∧
      (∀ n, 0<n → |ghost b n| ≤ (D:ℤ)) ∧
      (∀ n, 0<n → n<2*D → ghost a n = ghost b n) ∧
      ghost a (2*D) ≠ ghost b (2*D) := by
  refine ⟨delta 1 (-(D:ℤ)), delta 1 (-(D:ℤ)) + delta (2*D) 1, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [ghost_delta _ _ _ hn]
    simp
  · intro n hn
    rw [ghost_add,ghost_delta _ _ _ hn,ghost_delta _ _ _ hn]
    simp only [one_dvd, ite_true, Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one]
    split_ifs
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [add_zero, abs_neg, abs_of_nonneg (by omega)]
  · intro n hn hnD
    rw [ghost_add,ghost_delta _ _ _ hn,ghost_delta _ _ _ hn]
    have hd : ¬ 2*D ∣ n := fun h => by have hle := Nat.le_of_dvd hn h; omega
    simp [hd]
  · have hp : 0<2*D := by omega
    rw [ghost_add,ghost_delta _ _ _ hp,ghost_delta _ _ _ hp]
    simp
    omega


end ElasticMathematics.Checkpoint035
