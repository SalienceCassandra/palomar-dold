module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


/-!
# Exact prefix thresholds for signed and nonnegative weighted divisor expansions

Section 5 (prefix part) and the start of Section 6. All tests are on strictly
positive integers. The sum at 0 is empty and the coefficient at 0 is ignored.
No monotonicity, multiplicativity or asymptotic convention is required.
-/

namespace Observation.Prefix
open scoped BigOperators

def word (a : ℕ → ℕ) (b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ n.divisors, (a i : ℤ) * b i

def Signed (a : ℕ → ℕ) (D : ℕ) (b : ℕ → ℤ) : Prop :=
  ∀ n, 0 < n → |word a b n| ≤ (D : ℤ)

/-- Nonnegativity is imposed on the integer coefficients. -/
def Positive (a : ℕ → ℕ) (D : ℕ) (b : ℕ → ℤ) : Prop :=
  Signed a D b ∧ ∀ n, 0 < n → 0 ≤ b n

def Identifies (a : ℕ → ℕ) (C : (ℕ → ℤ) → Prop) (N : ℕ) : Prop :=
  ∀ b c, C b → C c →
    (∀ i, 0 < i → i ≤ N → word a b i = word a c i) →
    ∀ i, 0 < i → word a b i = word a c i

theorem inversion (a : ℕ → ℕ) (b : ℕ → ℤ) (n : ℕ) (hn : 0 < n) :
    (a n : ℤ) * b n =
      ∑ u ∈ n.divisors, ArithmeticFunction.moebius (n / u) * word a b u := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => (a i : ℤ) * b i) (g := word a b)).mp (fun _ _ => rfl) n hn
  have hs := Nat.sum_divisorsAntidiagonal'
      (n := n) (fun i j => ArithmeticFunction.moebius i * word a b j)
  exact (show (∑ x ∈ n.divisorsAntidiagonal,
    ArithmeticFunction.moebius x.1 * word a b x.2) = (a n : ℤ) * b n from
      by simpa using h).symm.trans hs

/-- Recover each coefficient of the prefix, even without any amplitude bound. -/
theorem unique_expansion (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i)
    (b c : ℕ → ℤ) (n : ℕ) (hn : 0 < n)
    (h : ∀ i, 0 < i → i ≤ n → word a b i = word a c i) : b n = c n := by
  have hne : (a n : ℤ) ≠ 0 := by exact_mod_cast (ha n hn).ne'
  apply mul_left_cancel₀ hne
  rw [inversion a b n hn, inversion a c n hn]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Nat.pos_of_mem_divisors hi) (Nat.le_of_dvd hn (Nat.mem_divisors.mp hi).1)]

theorem coefficient_bound (a : ℕ → ℕ) (D : ℕ) (b : ℕ → ℤ) (hb : Signed a D b)
    (n : ℕ) (hn : 0 < n) :
    |(a n : ℤ) * b n| ≤ (D : ℤ) * n.divisors.card := by
  rw [inversion a b n hn]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _u ∈ n.divisors, (D : ℤ) := by
      apply Finset.sum_le_sum
      intro u hu
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ArithmeticFunction.abs_moebius_le_one
        (abs_nonneg _)).trans (by rw [one_mul]; exact hb u (Nat.pos_of_mem_divisors hu))
    _ = (D : ℤ) * n.divisors.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem weight_le_mass (m : ℕ) (k : ℤ) (hk : k ≠ 0) :
    (m : ℤ) ≤ |(m : ℤ) * k| := by
  have hone : (1 : ℤ) ≤ |k| := by
    rcases abs_cases k with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have h0 : (0 : ℤ) ≤ m := by omega
  rw [abs_mul, abs_of_nonneg h0]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hone h0

theorem active_bound (a : ℕ → ℕ) (D : ℕ) (b : ℕ → ℤ) (hb : Signed a D b)
    (n : ℕ) (hn : 0 < n) (hne : b n ≠ 0) :
    a n ≤ D * n.divisors.card := by
  exact_mod_cast (weight_le_mass (a n) (b n) hne).trans (coefficient_bound a D b hb n hn)

theorem word_sub (a : ℕ → ℕ) (b c : ℕ → ℤ) (n : ℕ) :
    word a (b-c) n = word a b n - word a c n := by
  simp [word, mul_sub, Finset.sum_sub_distrib]

theorem active_difference_bound (a : ℕ → ℕ) (D : ℕ) (b c : ℕ → ℤ)
    (hb : Signed a D b) (hc : Signed a D c)
    (n : ℕ) (hn : 0 < n) (hne : b n ≠ c n) :
    a n ≤ 2 * D * n.divisors.card := by
  have hs : Signed a (2*D) (b-c) := by
    intro i hi
    rw [word_sub]
    apply (abs_sub _ _).trans
    have h1 := hb i hi
    have h2 := hc i hi
    omega
  exact active_bound a _ _ hs n hn (sub_ne_zero.mpr hne)

theorem leading_difference (a : ℕ → ℕ) (b c : ℕ → ℤ) (n : ℕ) (hn : 0 < n)
    (h : ∀ d, 0 < d → d < n → b d = c d) :
    word a b n - word a c n = (a n : ℤ) * (b n - c n) := by
  rw [← word_sub]
  unfold word
  rw [Finset.sum_eq_single_of_mem n (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩)]
  · rfl
  intro d hd hdn
  have hlt := lt_of_le_of_ne (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1) hdn
  simp [h d (Nat.pos_of_mem_divisors hd) hlt]

/-- Sufficient prefix criterion for any class of a given pointwise diameter. -/
theorem sufficient (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i)
    (C : (ℕ → ℤ) → Prop) (M N : ℕ)
    (hdiam : ∀ b c, C b → C c → ∀ i, 0 < i → |word a b i - word a c i| ≤ (M : ℤ))
    (hcut : ∀ i, 0 < i → a i ≤ M → i ≤ N) :
    Identifies a C N := by
  intro b c hb hc hpre n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : n ≤ N
    · exact hpre n hn h
    have hprev : ∀ d, 0 < d → d < n → b d = c d := by
      intro d hd hdn
      exact unique_expansion a ha b c d hd
        (fun i hi hid => ih i (lt_of_le_of_lt hid hdn) hi)
    have he := leading_difference a b c n hn hprev
    by_contra hne
    have hnz : b n - c n ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at he
      exact hne (sub_eq_zero.mp he)
    have hle := weight_le_mass (a n) (b n - c n) hnz
    rw [← he] at hle
    exact h (hcut n hn (by exact_mod_cast hle.trans (hdiam b c hb hc n hn)))


/-- The coefficient supported at d gives one pulse on the positive multiples of d. -/
def spike (d : ℕ) (c : ℤ) (i : ℕ) := if i = d then c else 0

theorem word_spike (a : ℕ → ℕ) (d : ℕ) (c : ℤ) (n : ℕ) (hn : 0 < n) :
    word a (spike d c) n = if d ∣ n then (a d : ℤ) * c else 0 := by
  unfold word spike
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
  simp [Nat.mem_divisors, hn.ne']

theorem word_add (a : ℕ → ℕ) (b c : ℕ → ℤ) (n : ℕ) :
    word a (b+c) n = word a b n + word a c n := by
  simp [word, mul_add, Finset.sum_add_distrib]

/-- Sharpening of the prefix lower bound. All witnesses for different d
share the same base word and differ exactly at the multiples of d. -/
theorem signed_witness (a : ℕ → ℕ) (ha1 : a 1 = 1) (D d : ℕ) (hp : 0 < a d)
    (hle : a d ≤ 2 * D) :
    Signed a D (spike 1 (-(D : ℤ))) ∧
    Signed a D (spike 1 (-(D : ℤ)) + spike d 1) ∧
    ∀ n, 0 < n →
      (word a (spike 1 (-(D : ℤ))) n ≠ word a (spike 1 (-(D : ℤ)) + spike d 1) n ↔ d ∣ n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp [word_spike _ _ _ _ hn, ha1]
  · intro n hn
    rw [word_add, word_spike _ _ _ _ hn, word_spike _ _ _ _ hn]
    simp only [ha1, one_dvd, ite_true, Nat.cast_one, one_mul, mul_one, abs_le]
    split_ifs <;> omega
  · intro n hn
    rw [word_add, word_spike _ d _ _ hn]
    simp [hp.ne']

theorem positive_witness (a : ℕ → ℕ) (D d : ℕ) (hp : 0 < a d) (hle : a d ≤ D) :
    Positive a D 0 ∧ Positive a D (spike d 1) ∧
    ∀ n, 0 < n → (word a 0 n ≠ word a (spike d 1) n ↔ d ∣ n) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro n hn
    simp [word]
  · intro n hn
    simp
  · intro n hn
    rw [word_spike _ _ _ _ hn, abs_le]
    simp only [mul_one]
    split_ifs <;> omega
  · intro n hn
    unfold spike
    split_ifs <;> omega
  · intro n hn
    rw [word_spike _ _ _ _ hn]
    by_cases h : d ∣ n <;> simp [h, word]
    omega

theorem necessary (a : ℕ → ℕ) (C : (ℕ → ℤ) → Prop) (N d : ℕ) (hd : 0 < d)
    (hs : Identifies a C N) {b c : ℕ → ℤ} (hb : C b) (hc : C c)
    (hh : ∀ n, 0 < n → (word a b n ≠ word a c n ↔ d ∣ n)) : d ≤ N := by
  by_contra h
  apply (hh d hd).mpr dvd_rfl
  apply hs b c hb hc _ d hd
  intro i hi hin
  by_contra hne
  exact h ((Nat.le_of_dvd hi ((hh i hi).mp hne)).trans hin)

/-- Signed coefficients. A prefix suffices exactly when it covers the
whole weight sublevel set at diameter 2D. -/
theorem signed_iff (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i)
    (ha1 : a 1 = 1) (D N : ℕ) :
    Identifies a (Signed a D) N ↔ ∀ i, 0 < i → a i ≤ 2 * D → i ≤ N := by
  constructor
  · intro h i hi hle
    obtain ⟨hb, hc, hh⟩ := signed_witness a ha1 D i (ha i hi) hle
    exact necessary a _ N i hi h hb hc hh
  · intro hcut
    apply sufficient a ha _ (2*D) N _ hcut
    intro b c hb hc i hi
    apply (abs_sub _ _).trans
    have h1 := hb i hi
    have h2 := hc i hi
    omega

theorem word_nonneg (a : ℕ → ℕ) (b : ℕ → ℤ) (hb : ∀ d, 0 < d → 0 ≤ b d)
    (n : ℕ) : 0 ≤ word a b n := by
  unfold word
  exact Finset.sum_nonneg (fun d hd =>
    mul_nonneg (Int.natCast_nonneg _) (hb d (Nat.pos_of_mem_divisors hd)))

/-- Nonnegative coefficients. No normalization at weight one is needed. -/
theorem positive_iff (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i) (D N : ℕ) :
    Identifies a (Positive a D) N ↔ ∀ i, 0 < i → a i ≤ D → i ≤ N := by
  constructor
  · intro h i hi hle
    obtain ⟨hb, hc, hh⟩ := positive_witness a D i (ha i hi) hle
    exact necessary a _ N i hi h hb hc hh
  · intro hcut
    apply sufficient a ha _ D N _ hcut
    intro b c hb hc i hi
    have h1 := le_of_abs_le (hb.1 i hi)
    have h2 := le_of_abs_le (hc.1 i hi)
    have h3 := word_nonneg a b hb.2 i
    have h4 := word_nonneg a c hc.2 i
    rw [abs_le]
    omega

/-- Exact optimal length when m is the largest eligible index.
The iff statement also covers empty or unbounded sublevel sets. -/
theorem signed_optimal (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i)
    (ha1 : a 1 = 1) (D m : ℕ)
    (hm : IsGreatest {i : ℕ | 0 < i ∧ a i ≤ 2 * D} m) :
    IsLeast {N : ℕ | Identifies a (Signed a D) N} m := by
  exact ⟨(signed_iff a ha ha1 D m).mpr (fun _ hi hv => hm.2 ⟨hi, hv⟩),
    fun N hN => (signed_iff a ha ha1 D N).mp hN m hm.1.1 hm.1.2⟩

theorem positive_optimal (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i) (D m : ℕ)
    (hm : IsGreatest {i : ℕ | 0 < i ∧ a i ≤ D} m) :
    IsLeast {N : ℕ | Identifies a (Positive a D) N} m := by
  exact ⟨(positive_iff a ha D m).mpr (fun _ hi hv => hm.2 ⟨hi, hv⟩),
    fun N hN => (positive_iff a ha D N).mp hN m hm.1.1 hm.1.2⟩

theorem dold_signed (D : ℕ) (hD : 0 < D) :
    IsLeast {N : ℕ | Identifies id (Signed id D) N} (2*D) := by
  apply signed_optimal id (fun _ hi => hi) rfl
  exact ⟨⟨by omega, le_rfl⟩, fun _ h => h.2⟩

theorem dold_nonnegative (D : ℕ) (hD : 0 < D) :
    IsLeast {N : ℕ | Identifies id (Positive id D) N} D := by
  apply positive_optimal id (fun _ hi => hi)
  exact ⟨⟨hD, le_rfl⟩, fun _ h => h.2⟩

end Observation.Prefix
