module

public import Observation.Orthogonal
public import Observation.Prefix

@[expose] public section


/-! # Bounds for a block with no mixed interactions

A common law on the small grid allows simultaneous control of every
one-coordinate slice using just the uniform bound on all subset sums.
-/

namespace Observation.Single
open Finset Observation.Gram Observation.Orthogonal Observation.Prefix

lemma subset_l1 {D : ℕ} (B : Finset ℕ) (f : ℕ → ℤ)
    (hf : ∀ A ⊆ B, |∑ p ∈ A, f p| ≤ (D:ℤ)) :
    (∑ p ∈ B, |f p|) ≤ 2 * (D:ℤ) := by
  let X := B.filter (fun p => 0 ≤ f p)
  let Y := B.filter (fun p => f p < 0)
  have hX := (abs_le.mp (hf X (filter_subset _ _))).2
  have hY := (abs_le.mp (hf Y (filter_subset _ _))).1
  calc
    _ = (∑ p ∈ X, f p) - ∑ p ∈ Y, f p := by
      unfold X Y
      rw [sum_filter, sum_filter, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      rcases lt_or_ge (f p) 0 with h | h
      · simp [not_le.mpr h,h,abs_of_neg h]
      · simp [h,not_lt.mpr h,abs_of_nonneg h]
    _ ≤ _ := by linarith

theorem slice_bound {S P T p : ℕ} (hS : S ≠ 0) {w : ℕ → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hw' : Tail S w) (hp : P ≤ p)
    (c : ℕ → ℤ) (hc : ∀ u ∈ S.divisors, ((p*u:ℕ):ℤ) ∣ c u)
    (ht : ∀ u ∈ S.divisors, c u ≠ 0 → u.divisors.card ≤ T) :
    (P:ℝ) * (S.divisors.filter (fun u => c u ≠ 0)).card ≤
      (T:ℝ)^2 * ∑ v ∈ S.divisors, w v * |((∑ i ∈ v.divisors, c i : ℤ):ℝ)| := by
  let s := S.divisors.filter fun u => c u ≠ 0
  have hn : 0 ≤ ∑ v ∈ S.divisors, w v * |((∑ i ∈ v.divisors, c i : ℤ):ℝ)| :=
    sum_nonneg fun v _ => mul_nonneg (hw v) (abs_nonneg _)
  by_cases h : s.Nonempty
  · let u := s.max' h
    obtain ⟨hu,hne⟩ := mem_filter.mp (show u ∈ s from s.max'_mem h)
    have count : s.card ≤ u := by
      have hsub : s ⊆ Icc 1 u := by
        intro i hi
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hi).1,le_max' s i hi⟩
      simpa [Nat.card_Icc] using card_le_card hsub
    have maxa : ∀ i ∈ S.divisors, u ∣ i → i ≠ u → (c i:ℝ) = 0 := by
      intro i hi hud hin
      by_cases hz : c i = 0
      · simp [hz]
      · exact (hin (le_antisymm (le_max' s i (mem_filter.mpr ⟨hi,hz⟩))
          (Nat.le_of_dvd (Nat.pos_of_mem_divisors hi) hud))).elim
    have low : ((p*u:ℕ):ℤ) ≤ |c u| := by
      obtain ⟨z,hz⟩ := hc u hu
      have hz' : z ≠ 0 := by intro h0; simp [hz,h0] at hne
      rw [hz]
      exact weight_le_mass _ _ hz'
    have hmax := l1_bound hS hw' hw (fun i => (c i:ℝ)) u (Nat.mem_divisors.mp hu).1 maxa
    have ht' : tau u ≤ (T : ℝ) := Nat.cast_le.mpr (ht u hu hne)
    calc
      _ ≤ ((p*u:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul hp count
      _ ≤ |(c u:ℝ)| := by exact_mod_cast low
      _ ≤ tau u ^ 2 * ∑ v ∈ S.divisors, w v * |((∑ i ∈ v.divisors, c i : ℤ):ℝ)| := by
        simp only [Int.cast_sum]
        exact hmax
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) ht' _) hn
  · have hs : s.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    change (P:ℝ) * s.card ≤ _
    rw [hs,Nat.cast_zero,mul_zero]
    exact mul_nonneg (sq_nonneg _) hn

theorem block_bound {S P T D : ℕ} (hS : S ≠ 0) (B : Finset ℕ)
    (hb : ∀ p ∈ B, P ≤ p ∧ 0 < p) (c : ℕ → ℕ → ℤ)
    (hc : ∀ p ∈ B, ∀ u ∈ S.divisors, ((p*u:ℕ):ℤ) ∣ c p u)
    (ht : ∀ p ∈ B, ∀ u ∈ S.divisors, c p u ≠ 0 → u.divisors.card ≤ T)
    (hf : ∀ v ∈ S.divisors, ∀ A ⊆ B, |∑ p ∈ A, ∑ u ∈ v.divisors, c p u| ≤ (D:ℤ)) :
    P * (∑ p ∈ B, (S.divisors.filter (fun u => c p u ≠ 0)).card) ≤ 2 * D * T^2 := by
  obtain ⟨w,hw,hs,htail⟩ := Observation.Law.exists_law S hS
  let f (v p : ℕ) := ∑ u ∈ v.divisors, c p u
  have hv (v : ℕ) (h : v ∈ S.divisors) : (∑ p ∈ B, |(f v p : ℝ)|) ≤ 2 * (D:ℝ) := by
    exact_mod_cast subset_l1 B (f v) (hf v h)
  have hreal : (P:ℝ) * (∑ p ∈ B, ((S.divisors.filter (fun u => c p u ≠ 0)).card : ℝ)) ≤
      2 * (D:ℝ) * (T:ℝ)^2 := by
    calc
      _ ≤ ∑ p ∈ B, (T:ℝ)^2 * ∑ v ∈ S.divisors, w v * |(f v p:ℝ)| := by
        rw [mul_sum]
        exact sum_le_sum fun p h => slice_bound hS hw htail (hb p h).1 (c p) (hc p h) (ht p h)
      _ = (T:ℝ)^2 * ∑ v ∈ S.divisors, w v * ∑ p ∈ B, |(f v p:ℝ)| := by
        rw [← mul_sum,sum_comm]
        simp only [mul_sum]
      _ ≤ (T:ℝ)^2 * ∑ v ∈ S.divisors, w v * (2 * D) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun v h =>
          mul_le_mul_of_nonneg_left (hv v h) (hw v)) (sq_nonneg _)
      _ = _ := by rw [← sum_mul,hs]; ring
  exact_mod_cast hreal


/-- Split a divisor sum over coprime components. -/
theorem sum_div_coprime {v m : ℕ} (hvm : v.Coprime m) (f : ℕ → ℤ) :
    (∑ d ∈ (v*m).divisors, f d) = ∑ u ∈ v.divisors, ∑ z ∈ m.divisors, f (u*z) := by
  rw [← sum_product']
  refine sum_bij' (fun d _ => (d.gcd v,d.gcd m)) (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    have hne := (Nat.mem_divisors.mp hd).2
    exact mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,left_ne_zero_of_mul hne⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,right_ne_zero_of_mul hne⟩⟩
  · intro x hx
    obtain ⟨hu,hz⟩ := mem_product.mp hx
    obtain ⟨hu,hu'⟩ := Nat.mem_divisors.mp hu
    obtain ⟨hz,hz'⟩ := Nat.mem_divisors.mp hz
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hu hz,mul_ne_zero hu' hz'⟩
  · intro d hd
    exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hvm).mpr (Nat.mem_divisors.mp hd).1
  · rintro ⟨u,z⟩ hx
    obtain ⟨hu,hz⟩ := mem_product.mp hx
    have huv := (Nat.mem_divisors.mp hu).1
    have hzm := (Nat.mem_divisors.mp hz).1
    exact Prod.ext ((hvm.symm.of_dvd_left hzm).gcd_mul_right_cancel u |>.trans
        (Nat.gcd_eq_left huv)) ((hvm.of_dvd_left huv).gcd_mul_left_cancel z |>.trans
        (Nat.gcd_eq_left hzm))
  · intro d hd
    exact congrArg f ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hvm).mpr
      (Nat.mem_divisors.mp hd).1).symm

def interaction (b : ℕ → ℤ) (j p u : ℕ) : ℤ :=
  ∑ k ∈ range j, ((u * p^(k+1) : ℕ):ℤ) * b (u * p^(k+1))

theorem interaction_slice (b : ℕ → ℤ) (j : ℕ) {v p : ℕ} (hvp : v.Coprime p)
    (hp : p.Prime) :
    (∑ u ∈ v.divisors, interaction b j p u) = word id b (v * p^j) - word id b v := by
  apply eq_sub_iff_add_eq.mpr
  unfold word
  rw [sum_div_coprime (hvp.pow_right j), ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ']
  simp only [interaction, pow_zero, mul_one, id_eq]

theorem interaction_dvd (b : ℕ → ℤ) (j p u : ℕ) :
    ((p * u:ℕ):ℤ) ∣ interaction b j p u := by
  refine dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
  have h : p * u ∣ u * p^(k+1) := by
    rw [mul_comm p u,pow_succ']
    exact mul_dvd_mul (dvd_refl u) (dvd_mul_right p _)
  exact_mod_cast h

/-- A block evaluation with all mixed terms absent. -/
def AdditiveBlock (S j : ℕ) (B : Finset ℕ) (b : ℕ → ℤ) : Prop :=
  ∀ v ∈ S.divisors, ∀ A ⊆ B,
    word id b (v * ∏ p ∈ A, p^j) = ∑ p ∈ A, word id b (v * p^j)

theorem zero_base {S j : ℕ} {B : Finset ℕ} {b : ℕ → ℤ} (hh : AdditiveBlock S j B b)
    (v : ℕ) (hv : v ∈ S.divisors) : word id b v = 0 := by
  simpa using hh v hv ∅ (empty_subset _)

theorem subset_slices {S j D : ℕ} {B : Finset ℕ} {b : ℕ → ℤ} (hs : Signed id D b)
    (hb : ∀ p ∈ B, p.Prime ∧ S.Coprime p) (hh : AdditiveBlock S j B b)
    (v : ℕ) (hv : v ∈ S.divisors) (A : Finset ℕ) (ha : A ⊆ B) :
    |∑ p ∈ A, ∑ u ∈ v.divisors, interaction b j p u| ≤ (D:ℤ) := by
  have he : (∑ p ∈ A, ∑ u ∈ v.divisors, interaction b j p u) =
      word id b (v * ∏ p ∈ A, p^j) := by
    rw [hh v hv A ha]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hpr,hco⟩ := hb p (ha hp)
    rw [interaction_slice _ _ (hco.of_dvd_left (Nat.mem_divisors.mp hv).1) hpr,
      zero_base hh v hv, sub_zero]
  rw [he]
  exact hs _ (mul_pos (Nat.pos_of_mem_divisors hv)
    (prod_pos fun p hp => pow_pos (hb p (ha hp)).1.pos j))

theorem interaction_bound {S P T D j : ℕ} {b : ℕ → ℤ} (hS : S ≠ 0) (B : Finset ℕ)
    (hb : ∀ p ∈ B, p.Prime ∧ S.Coprime p) (hl : ∀ p ∈ B, P ≤ p)
    (hs : Signed id D b) (hh : AdditiveBlock S j B b)
    (ht : ∀ p ∈ B, ∀ u ∈ S.divisors, ∀ k < j,
      b (u * p^(k+1)) ≠ 0 → u.divisors.card ≤ T) :
    P * (∑ p ∈ B, (S.divisors.filter
      (fun u => interaction b j p u ≠ 0)).card) ≤ 2 * D * T^2 := by
  refine block_bound hS B (fun p hp => ⟨hl p hp,(hb p hp).1.pos⟩) (interaction b j)
    (fun p _ u _ => interaction_dvd b j p u) ?_ (subset_slices hs hb hh)
  intro p hp u hu hne
  obtain ⟨k,hk,hk'⟩ := exists_ne_zero_of_sum_ne_zero hne
  exact ht p hp u hu k (mem_range.mp hk) (right_ne_zero_of_mul hk')

/-- Deleting all interactions containing two distinct primes makes the
word additive in the remaining block, at any common exponent. -/
theorem additive_of_no_mixed {S : ℕ} {B : Finset ℕ} {b : ℕ → ℤ}
    (hb : ∀ p ∈ B, p.Prime ∧ S.Coprime p)
    (h0 : ∀ v ∈ S.divisors, word id b v = 0)
    (hmix : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → ∀ n, p*q ∣ n → b n = 0)
    (j : ℕ) : AdditiveBlock S j B b := by
  intro v hv A hA
  have hvd := (Nat.mem_divisors.mp hv).1
  induction A using Finset.induction_on with
  | empty => simpa using h0 v hv
  | @insert p A hp ih =>
    have hpB := hA (mem_insert_self p A)
    obtain ⟨hpr,hs⟩ := hb p hpB
    have hvp := hs.of_dvd_left hvd
    have haB : A ⊆ B := (subset_insert _ _).trans hA
    let m := ∏ q ∈ A, q^j
    have hm : m ≠ 0 := prod_ne_zero_iff.mpr fun q hq => pow_ne_zero j (hb q (haB hq)).1.ne_zero
    have hvm : v.Coprime m := Nat.coprime_prod_right_iff.mpr fun q hq =>
      ((hb q (haB hq)).2.of_dvd_left hvd).pow_right _
    have hmp : m.Coprime p := by
      apply Nat.Coprime.symm
      refine Nat.coprime_prod_right_iff.mpr fun q hq => Nat.Coprime.pow_right _ ?_
      exact (Nat.coprime_primes hpr (hb q (haB hq)).1).mpr (by rintro rfl; contradiction)
    have hinv : (∑ d ∈ (v*m).divisors, interaction b j p d) =
        ∑ d ∈ v.divisors, interaction b j p d := by
      rw [sum_div_coprime hvm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_eq_single 1]
      · simp
      · intro z hz hn
        obtain ⟨q,hq,hqz⟩ := Nat.exists_prime_and_dvd hn
        have hqA : q ∈ A := by
          by_contra h
          have hqm : q.Coprime m := by
            refine Nat.coprime_prod_right_iff.mpr fun t ht => Nat.Coprime.pow_right _ ?_
            exact (Nat.coprime_primes hq (hb t (haB ht)).1).mpr (by rintro rfl; contradiction)
          exact (hq.coprime_iff_not_dvd.mp hqm) (hqz.trans (Nat.mem_divisors.mp hz).1)
        have hpq : p ≠ q := by rintro rfl; contradiction
        refine sum_eq_zero fun k _ => ?_
        have hdiv : p*q ∣ d*z*p^(k+1) := by
          rw [mul_comm p q,pow_succ']
          exact mul_dvd_mul (hqz.trans (dvd_mul_left _ _)) (dvd_mul_right _ _)
        rw [hmix p hpB q (haB hqA) hpq _ hdiv, mul_zero]
      · exact fun h => (h (Nat.one_mem_divisors.mpr hm)).elim
    rw [interaction_slice b j (Nat.coprime_mul_iff_left.mpr ⟨hvp,hmp⟩) hpr,
      interaction_slice b j hvp hpr,h0 v hv,sub_zero] at hinv
    rw [prod_insert hp,sum_insert hp,← ih haB,mul_left_comm, mul_comm (p^j)]
    exact sub_eq_iff_eq_add.mp hinv

/-- Invert all slices up to j on a small divisor grid. -/
theorem slices_zero {S p j : ℕ} {b : ℕ → ℤ} (hp : p.Prime) (hs : S.Coprime p)
    (hz : ∀ v ∈ S.divisors, ∀ k ≤ j, word id b (v*p^k) = 0)
    (u : ℕ) (hu : u ∈ S.divisors) : b (u*p^j) = 0 := by
  have hu' := Nat.mem_divisors.mp hu
  have hup := (hs.of_dvd_left hu'.1).pow_right j
  have hpos := mul_pos (Nat.pos_of_mem_divisors hu) (pow_pos hp.pos j)
  have h := inversion id b _ hpos
  rw [sum_div_coprime hup] at h
  have he : ((u*p^j:ℕ):ℤ) * b (u*p^j) = 0 := by
    refine h.trans (sum_eq_zero fun d hd => sum_eq_zero fun z hz' => ?_)
    obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hz').1
    rw [hz d (Nat.divisors_subset_of_dvd hu'.2 hu'.1 hd) k hk,mul_zero]
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hpos.ne')

end Observation.Single
