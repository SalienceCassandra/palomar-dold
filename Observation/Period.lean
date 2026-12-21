module

public import Observation.PrimeProduct
public import ElasticMathematics.Completion035
public import Observation.Chebyshev

@[expose] public section


/-!
# Finite prime products and the last obstruction
The lower estimates from Sections 13–14 are independent of prime asymptotics.
-/
namespace Observation.Period
open Finset Chebyshev
open ElasticMathematics Checkpoint035 Edges035 FiniteEdges035 Completion035

def budgets (x : ℕ) :=
  (primesLE x).powerset.filter fun A => (∑ p ∈ A, p) ≤ x

def h (x : ℕ) : ℕ := (budgets x).sup (fun A => ∏ p ∈ A, p)

theorem mem_budgets {x : ℕ} {A : Finset ℕ} :
    A ∈ budgets x ↔ (∀ p ∈ A, Nat.Prime p) ∧ (∑ p ∈ A, p) ≤ x := by
  rw [budgets, mem_filter, mem_powerset]
  constructor
  · rintro ⟨hs,hx⟩
    exact ⟨fun p hp => (mem_primesLE.mp (hs hp)).1,hx⟩
  rintro ⟨hp,hx⟩
  refine ⟨?_,hx⟩
  intro p hpA
  have hle := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hpA
  exact mem_primesLE.mpr ⟨hp _ hpA, hle.trans hx⟩

theorem product_le_h (x : ℕ) (A : Finset ℕ) (hp : ∀ p ∈ A, Nat.Prime p)
    (hs : ∑ p ∈ A, p ≤ x) : ∏ p ∈ A, p ≤ h x :=
  Finset.le_sup (f := fun T => ∏ p ∈ T, p) (mem_budgets.mpr ⟨hp,hs⟩)

theorem h_pos (x : ℕ) : 0 < h x := by
  have h1 := product_le_h x ∅ (by simp) (by simp)
  exact lt_of_lt_of_le Nat.zero_lt_one (by simpa using h1)

theorem h_attained (x : ℕ) :
    ∃ A : Finset ℕ, (∀ p ∈ A, Nat.Prime p) ∧ (∑ p ∈ A,p) ≤ x ∧
      h x = ∏ p ∈ A,p := by
  have h0 : (budgets x).Nonempty := ⟨∅, mem_budgets.mpr (by simp)⟩
  obtain ⟨A,hA,hm⟩ := Finset.exists_mem_eq_sup (budgets x) h0 (fun T => ∏ p ∈ T,p)
  exact ⟨A,(mem_budgets.mp hA).1,(mem_budgets.mp hA).2,hm⟩

/-- A shortest offending list fits the product bound by deleting its last prime. -/
theorem sum_le_of_fit (x : ℕ) (A : Finset ℕ) (hp : ∀ p ∈ A, Nat.Prime p)
    (hx : ∀ p ∈ A, p ≤ x)
    (hf : ∀ B ⊆ A, (∏ p ∈ B,p) ≤ h x * x → (∑ p ∈ B,p) ≤ x) :
    (∑ p ∈ A,p) ≤ x := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hd ih =>
    have hp' : ∀ q ∈ A, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have hx' : ∀ q ∈ A, q ≤ x := fun q hq => hx q (mem_insert_of_mem hq)
    have hsum := ih hp' hx' (fun B hB => hf B (hB.trans (subset_insert _ _)))
    apply hf _ (Finset.Subset.refl _)
    rw [prod_insert hd, Nat.mul_comm p]
    exact Nat.mul_le_mul (product_le_h x A hp' hsum) (hx p (mem_insert_self _ _))

def small (x y : ℕ) := ∏ p ∈ primesLE y, p ^ Nat.log p x

theorem small_pos (x y : ℕ) : 0 < small x y :=
  Finset.prod_pos (fun _ hp => pow_pos (mem_primesLE.mp hp).1.pos _)

theorem small_coprime (x y p : ℕ) (hp : Nat.Prime p) (h : y < p) :
    p.Coprime (small x y) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨q,hq,hpq⟩ := (hp.dividesProduct (S := primesLE y) (fun q => q ^ Nat.log q x)).mp hd
  have hq' := mem_primesLE.mp hq
  have he := (Nat.prime_dvd_prime_iff_eq hp hq'.1).mp (hp.dvd_of_dvd_pow hpq)
  exact (not_le.mpr h) (he.symm ▸ hq'.2)

theorem small_cover {x y n : ℕ} (hn : 0 < n) (hx : n ≤ x)
    (h : ∀ p, Nat.Prime p → p ∣ n → p ≤ y) : n ∣ small x y := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases hk : k = 0
  · simp [hk]
  have hpn := dvd_trans (dvd_pow_self p hk) hpk
  have hmem := mem_primesLE.mpr ⟨hp,h p hp hpn⟩
  have hle := Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hn hpk).trans hx)
  exact dvd_trans (Nat.pow_dvd_pow p hle)
    (Finset.dvd_prod_of_mem (fun q => q ^ Nat.log q x) hmem)

def coeff (D : ℕ) (A : Finset ℕ) (i : ℕ) : ℤ :=
  (if i = 1 then -(D : ℤ) else 0) + (if i ∈ A then 1 else 0)

def sample (D : ℕ) (A : Finset ℕ) := ghost (coeff D A)

theorem formula (D : ℕ) (A : Finset ℕ) (n : ℕ) (hn : 0 < n) :
    sample D A n = -(D : ℤ) + ((∑ p ∈ A.filter (· ∣ n), p : ℕ) : ℤ) := by
  unfold sample ghost coeff
  have heq : n.divisors.filter (· ∈ A) = A.filter (· ∣ n) := by
    ext
    simp [Nat.mem_divisors, hn.ne', and_comm]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', ← Finset.sum_filter, heq, Nat.cast_sum]
  simp [Nat.mem_divisors, hn.ne']

theorem bounded (D : ℕ) (A : Finset ℕ) (hs : (∑ p ∈ A,p) ≤ 2*D) :
    ∀ n, 0 < n → |sample D A n| ≤ (D:ℤ) := by
  intro n hn
  have hsum : (∑ p ∈ A.filter (· ∣ n), p) ≤ 2*D :=
    (Finset.sum_le_sum_of_subset (filter_subset _ _)).trans hs
  rw [formula _ _ _ hn, abs_le]
  omega

def IsPeriod (w : ℕ → ℤ) (T : ℕ) : Prop :=
  0 < T ∧ ∀ n, 0 < n → w (n+T) = w n

theorem exact_period (D : ℕ) (A : Finset ℕ) (hp : ∀ p ∈ A, Nat.Prime p) :
    IsLeast {T : ℕ | IsPeriod (sample D A) T} (∏ p ∈ A,p) := by
  let M := ∏ p ∈ A,p
  have hM : 0 < M := Finset.prod_pos fun p h => (hp p h).pos
  have hdiv : ∀ p ∈ A, p ∣ M := fun _ h => Finset.dvd_prod_of_mem id h
  refine ⟨⟨hM,?_⟩,?_⟩
  · intro n hn
    have he : A.filter (· ∣ n + M) = A.filter (· ∣ n) := by
      exact Finset.filter_congr fun p h => (Nat.dvd_add_iff_left (hdiv p h)).symm
    rw [formula _ _ _ (by omega),formula _ _ _ hn,he]
  intro T ht
  have hT := ht.1
  apply Nat.le_of_dvd hT
  apply Finset.prod_primes_dvd _ (fun p h => (hp _ h).prime)
  intro p h
  have he := ht.2 M hM
  have hfull : A.filter (· ∣ M) = A := Finset.filter_true_of_mem hdiv
  rw [formula _ _ _ (by omega),formula _ _ _ hM,hfull] at he
  suffices p ∣ M + T from (Nat.dvd_add_iff_right (hdiv p h)).mpr this
  by_contra hnp
  have hsub : A.filter (· ∣ M+T) ⊆ A.erase p := by
    intro q hq
    obtain ⟨hqA,hqD⟩ := mem_filter.mp hq
    exact mem_erase.mpr ⟨fun eq => hnp (eq ▸ hqD),hqA⟩
  have hle : (∑ q ∈ A.filter (· ∣ M+T), q) ≤ ∑ q ∈ A.erase p,q :=
    Finset.sum_le_sum_of_subset hsub
  have hag := Finset.sum_erase_add A id h
  simp only [id_eq] at hag
  have hp0 := (hp p h).pos
  omega

theorem period_lower (D : ℕ) :
    ∃ w : ℕ → ℤ, Edges w ∧ (∀ n, 0 < n → |w n| ≤ (D:ℤ)) ∧
       IsLeast {T : ℕ | IsPeriod w T} (h (2*D)) := by
  obtain ⟨A,hp,hs,he⟩ := h_attained (2*D)
  rw [he]
  exact ⟨sample D A,ghost_edges _, bounded D A hs, exact_period D A hp⟩

end Observation.Period
