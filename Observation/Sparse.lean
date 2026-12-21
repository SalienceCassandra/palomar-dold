module

public import Observation.Divisor
public import Observation.Gram
public import Observation.Prefix
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! Finite quantitative support estimates for the ordinary Dold weights.
The variable T is a uniform divisor bound on active indices only. -/
namespace Observation.Sparse
open Finset Prefix

def tops (S : Finset ℕ) := S.filter fun d => ∀ i ∈ S, d ∣ i → d = i

theorem covered (S : Finset ℕ) (hs : ∀ d ∈ S, 0 < d) :
    S ⊆ (tops S).biUnion Nat.divisors := by
  intro d hd
  let U := S.filter (d ∣ ·)
  have h : U.Nonempty := ⟨d, mem_filter.mpr ⟨hd,dvd_rfl⟩⟩
  obtain ⟨hm,hdiv⟩ := mem_filter.mp (show U.max' h ∈ S.filter (d ∣ ·) from U.max'_mem h)
  refine mem_biUnion.mpr ⟨U.max' h, mem_filter.mpr ⟨hm, ?_⟩,
    Nat.mem_divisors.mpr ⟨hdiv, (hs _ hm).ne'⟩⟩
  intro i hi hdi
  exact le_antisymm (Nat.le_of_dvd (hs i hi) hdi)
    (le_max' U i (mem_filter.mpr ⟨hi,dvd_trans hdiv hdi⟩))

theorem card_by_tops (S : Finset ℕ) (hs : ∀ d ∈ S, 0 < d)
    (T : ℕ) (ht : ∀ d ∈ S, d.divisors.card ≤ T) :
    S.card ≤ (tops S).card * T := by
  calc
    _ ≤ _ := card_le_card (covered S hs)
    _ ≤ ∑ u ∈ tops S, u.divisors.card := card_biUnion_le
    _ ≤ ∑ _u ∈ tops S, T := sum_le_sum fun d hd => ht d (mem_filter.mp hd).1
    _ = _ := by simp

/-- At least half the indices have size at least half the cardinality. -/
theorem large_positive (S : Finset ℕ) (hs : ∀ d ∈ S, 0 < d) :
    S.card ≤ 2 * (S.filter fun i => S.card ≤ 2*i).card := by
  have hsub : S.filter (fun i => ¬ S.card ≤ 2*i) ⊆ Icc 1 (S.card/2) := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨hs _ h1, by omega⟩
  have h := card_le_card hsub
  rw [Nat.card_Icc] at h
  have h2 := card_union_le (S.filter fun i => S.card ≤ 2*i)
    (S.filter fun i => ¬ S.card ≤ 2*i)
  rw [filter_union_filter_not_eq] at h2
  omega

theorem cubic (M : Finset ℕ) (hp : ∀ d ∈ M, 0 < d) :
    M.card ^ 3 ≤ 8 * ∑ d ∈ M, d^2 := by
  let B := M.filter (fun i => M.card ≤ 2*i)
  calc
    _ = M.card * M.card^2 := by ring
    _ ≤ 2 * B.card * M.card^2 := Nat.mul_le_mul_right _ (large_positive M hp)
    _ = 2 * ∑ _d ∈ B, M.card^2 := by simp [mul_assoc]
    _ ≤ 2 * ∑ d ∈ B, 4*d^2 := by
      refine Nat.mul_le_mul_left _ (sum_le_sum fun d hd => ?_)
      have h := (mem_filter.mp hd).2
      simpa [mul_pow] using Nat.pow_le_pow_left h 2
    _ ≤ 2 * ∑ d ∈ M, 4*d^2 := Nat.mul_le_mul_left _
      (sum_le_sum_of_subset (filter_subset _ _))
    _ = _ := by rw [← mul_sum]; ring

theorem active_energy {L D T : ℕ} (hL : L ≠ 0) (b : ℕ → ℤ)
    (hb : Signed id D b) (S : Finset ℕ) (hsub : S ⊆ L.divisors)
    (hs : ∀ d ∈ L.divisors, d ∈ S ↔ b d ≠ 0)
    (ht : ∀ d ∈ S, d.divisors.card ≤ T) :
    ∑ d ∈ tops S, d^2 ≤ D^2 * T^2 := by
  let c := fun d : ℕ => (d : ℝ) * (b d : ℝ)
  have hmax : ∀ u ∈ tops S, ∀ i ∈ L.divisors, u ∣ i → i ≠ u → c i = 0 := by
    intro u hu i hi hui hne
    have hbi : b i = 0 := by
      by_contra hn
      exact hne ((mem_filter.mp hu).2 i ((hs i hi).mpr hn) hui).symm
    simp [c,hbi]
  have hval : ∀ v ∈ L.divisors, |∑ i ∈ v.divisors, c i| ≤ (D : ℝ) := by
    intro v hv
    have hi := hb v (Nat.pos_of_mem_divisors hv)
    simp only [word, id_eq] at hi
    unfold c
    exact_mod_cast hi
  have hE := Gram.divisor_bound_unconditional hL c (tops S)
    (fun _ hu => hsub (mem_filter.mp hu).1) hmax D hval
  have hR : ∑ d ∈ tops S, (d : ℝ)^2 ≤ (D : ℝ)^2 * (T : ℝ)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hE (sq_nonneg (T:ℝ)))
    rw [sum_mul]
    refine sum_le_sum fun d hd => ?_
    have hdS := (mem_filter.mp hd).1
    have hdp := Nat.pos_of_mem_divisors (hsub hdS)
    have hbn := (hs _ (hsub hdS)).mp hdS
    have hbi : (1 : ℤ) ≤ |b d| := by simpa using weight_le_mass 1 (b d) hbn
    have hbr : (1 : ℝ) ≤ |(b d : ℝ)| := by exact_mod_cast hbi
    have ht0 : 0 < Gram.tau d := by
      have hcard : 0 < d.divisors.card :=
        card_pos.mpr ⟨d, Nat.mem_divisors.mpr ⟨dvd_rfl, hdp.ne'⟩⟩
      unfold Gram.tau
      exact_mod_cast hcard
    have ht1 : Gram.tau d ≤ T := by unfold Gram.tau; exact_mod_cast ht d hdS
    calc
      _ ≤ (c d)^2 := by
        rw [← sq_abs (c d), show |c d| = d * |(b d : ℝ)| by simp [c,abs_mul]]
        exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hbr) _
      _ = (c d / Gram.tau d)^2 * Gram.tau d ^ 2 := by rw [← mul_pow, div_mul_cancel₀ _ ht0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le ht1 _) (sq_nonneg _)
  exact_mod_cast hR

/-- A uniform bound on all active divisor counts, including differences.
We take the maximum of the finite set of all eligible counts. -/
def candidates (D : ℕ) : Finset ℕ :=
  (Icc 1 (2*D * (6561 * (2*D)))).filter fun i => i ≤ 2*D*i.divisors.card

def cap (D : ℕ) := (candidates D).sup (fun i => i.divisors.card)

theorem cap_le {D i : ℕ} (hi : 0 < i) (he : i ≤ 2*D*i.divisors.card) :
    i.divisors.card ≤ cap D := by
  have hs := Divisor.explicit_subpower 2 i hi
  have hs' : i.divisors.card^2 ≤ (3^2)^(2^2) * i := hs
  have hh : i.divisors.card ≤ 6561 * (2*D) := by
    have hp : 0 < i.divisors.card := card_pos.mpr ⟨i,Nat.mem_divisors.mpr ⟨dvd_rfl,hi.ne'⟩⟩
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [← sq,mul_assoc]
    exact hs'.trans (Nat.mul_le_mul_left _ he)
  have hmem : i ∈ candidates D := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hi, he.trans (Nat.mul_le_mul_left _ hh)⟩,he⟩
  exact le_sup (f := fun i : ℕ => i.divisors.card) hmem

theorem cap_pos {D : ℕ} (hD : 1 ≤ D) : 0 < cap D := by
  have h := cap_le (D := D) (i := 1) (by decide) (by simp; omega)
  simp at h; omega

theorem cap_small (k : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ D : ℕ, 1 ≤ D → cap D ^ k ≤ C * D := by
  obtain ⟨C,hC,h⟩ := Divisor.active_subpower k
  refine ⟨C*2, by omega, fun D hD => ?_⟩
  have hm : (candidates D).Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr
    ⟨le_rfl,by change 0 < _; have : 0 < D := hD; positivity⟩,by simp; omega⟩⟩
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup (candidates D) hm (fun i => i.divisors.card)
  rw [cap,e,mul_assoc]
  exact h (2*D) i (mem_Icc.mp (mem_filter.mp hi).1).1 (mem_filter.mp hi).2

def support (D : ℕ) (b : ℕ → ℤ) :=
  (Icc 1 (D*cap D)).filter (fun i => b i ≠ 0)

theorem mem_support {D : ℕ} {b : ℕ → ℤ} (hb : Signed id D b) (d : ℕ) :
    d ∈ support D b ↔ 0 < d ∧ b d ≠ 0 := by
  constructor
  · intro hd
    exact ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  rintro ⟨hd,hne⟩
  have h : d ≤ D * d.divisors.card := active_bound id D b hb d hd hne
  have H := cap_le (D:=D) hd (h.trans (Nat.mul_le_mul_right _ (show D ≤ 2*D by omega)))
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,h.trans (Nat.mul_le_mul_left _ H)⟩,hne⟩

theorem small_coeff {D : ℕ} {b : ℕ → ℤ} (hb : Signed id D b)
    (d : ℕ) (hd : d ∈ support D b) :
    0 < d ∧ d ≤ D*cap D ∧ |b d| ≤ ((D*cap D : ℕ) : ℤ) := by
  obtain ⟨hp,hne⟩ := (mem_support hb _).mp hd
  have h : d ≤ D*d.divisors.card := active_bound id D b hb d hp hne
  have ht := cap_le (D:=D) hp (h.trans (Nat.mul_le_mul_right _ (show D ≤ 2*D by omega)))
  refine ⟨hp,(mem_Icc.mp (mem_filter.mp hd).1).2,?_⟩
  have hc := coefficient_bound id D b hb d hp
  rw [id_eq, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)] at hc
  have hu := le_mul_of_one_le_left (abs_nonneg (b d)) (show 1 ≤ (d : ℤ) by omega)
  exact (hu.trans hc).trans (by exact_mod_cast Nat.mul_le_mul_left D ht)

theorem signed_cube {D : ℕ} {b : ℕ → ℤ} (hb : Signed id D b) :
    (support D b).card^3 ≤ 8 * D^2 * cap D ^ 5 := by
  let S := support D b
  let L := (D*cap D).factorial
  have hL : L ≠ 0 := Nat.factorial_ne_zero _
  have hp : ∀ d ∈ S, 0 < d := fun d hd => ((mem_support hb d).mp hd).1
  have ht : ∀ d ∈ S, d.divisors.card ≤ cap D := by
    intro d hd
    exact cap_le (hp d hd) ((active_bound id D b hb d (hp d hd) ((mem_support hb d).mp hd).2).trans
      (Nat.mul_le_mul_right _ (show D ≤ 2*D by omega)))
  have hi : S ⊆ L.divisors := fun d hd => Nat.mem_divisors.mpr
    ⟨Nat.dvd_factorial (hp d hd) (small_coeff hb d hd).2.1, hL⟩
  have hE := active_energy hL b hb S hi
    (fun d hd => (mem_support hb d).trans (and_iff_right (Nat.pos_of_mem_divisors hd))) ht
  have hc := cubic (tops S) (fun d hd => hp d (mem_filter.mp hd).1)
  calc
    _ ≤ ((tops S).card * cap D)^3 := Nat.pow_le_pow_left (card_by_tops S hp _ ht) _
    _ = (tops S).card^3 * cap D ^ 3 := mul_pow _ _ _
    _ ≤ 8 * (D^2 * cap D ^ 2) * cap D ^ 3 :=
      Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul_left _ hE))
    _ = _ := by ring

theorem positive_square {D : ℕ} {b : ℕ → ℤ} (hb : Positive id D b) :
    (support D b).card^2 ≤ 4 * D := by
  let S := support D b
  let L := (D*cap D).factorial
  have hp : ∀ d ∈ S, 0 < d := fun d hd => ((mem_support hb.1 d).mp hd).1
  have hi : S ⊆ L.divisors := fun d hd => Nat.mem_divisors.mpr
    ⟨Nat.dvd_factorial (hp d hd) (small_coeff hb.1 d hd).2.1, Nat.factorial_ne_zero _⟩
  have hs : ∑ d ∈ S, d ≤ D := by
    have hi' : (∑ d ∈ S, (d:ℤ)) ≤ D := by
      refine le_trans ?_ ((le_abs_self _).trans (hb.1 L (Nat.factorial_pos _)))
      calc
        _ ≤ ∑ d ∈ S, (d:ℤ)*b d := by
          refine sum_le_sum fun d hd => le_mul_of_one_le_right (by omega) ?_
          have := hb.2 d (hp d hd)
          have := ((mem_support hb.1 d).mp hd).2
          omega
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hi (fun d hd _ =>
          mul_nonneg (by simp) (hb.2 _ (Nat.pos_of_mem_divisors hd)))
    rw [← Nat.cast_sum] at hi'
    exact_mod_cast hi'
  let B := S.filter (fun i => S.card ≤ 2*i)
  calc
    _ = S.card*S.card := sq _
    _ ≤ 2 * B.card * S.card := Nat.mul_le_mul_right _ (large_positive S hp)
    _ = 2 * ∑ _d ∈ B, S.card := by simp [mul_assoc]
    _ ≤ 2 * ∑ d ∈ B, 2*d := Nat.mul_le_mul_left _
      (sum_le_sum fun i hi => (mem_filter.mp hi).2)
    _ ≤ 2 * ∑ d ∈ S, 2*d := Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
    _ = 4 * ∑ d ∈ S, d := by rw [← mul_sum]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs

end Observation.Sparse
