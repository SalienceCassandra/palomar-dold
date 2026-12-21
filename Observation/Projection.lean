module

public import Observation.Sparse
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section


/-!
# Disjoint-block projection for Section 12

Four ordinary readings suffice to measure the part of a divisor expansion
supported outside two subgrids. Their gcd formulation works for any pair of
subgrids. For disjoint prime blocks every surviving index is at least the
product of the two lower scales. Restrict the original energy estimate to
the surviving maximal terms to bound the entire projected support.
-/
namespace Observation.Projection
open Finset Prefix Sparse

def cross (L A B : ℕ) (b : ℕ → ℤ) (d : ℕ) : ℤ :=
  if d ∣ L ∧ ¬ d ∣ A ∧ ¬ d ∣ B then b d else 0

theorem restrict_reading (b : ℕ → ℤ) (A : ℕ) {v : ℕ} (hv : v ≠ 0) :
    word id b (v.gcd A) =
    ∑ d ∈ v.divisors, if d ∣ A then (d:ℤ)*b d else 0 := by
  have he : (v.gcd A).divisors = v.divisors.filter (· ∣ A) := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hv, Nat.gcd_ne_zero_left hv]
  rw [word,he,sum_filter]
  rfl

theorem four_readings {v L : ℕ} (hv : v ∈ L.divisors) (A B : ℕ) (b : ℕ → ℤ) :
    word id (cross L A B b) v =
      word id b v - word id b (v.gcd A) - word id b (v.gcd B) +
      word id b (v.gcd (A.gcd B)) := by
  have hp := (Nat.pos_of_mem_divisors hv).ne'
  rw [restrict_reading b A hp, restrict_reading b B hp, restrict_reading b (A.gcd B) hp,
    word,word, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hdL := (Nat.mem_divisors.mp hd).1.trans (Nat.mem_divisors.mp hv).1
  by_cases hA : d ∣ A <;> by_cases hB : d ∣ B <;>
    simp [cross,hdL,hA,hB,Nat.dvd_gcd_iff]

def terms (L A B : ℕ) (b : ℕ → ℤ) := L.divisors.filter fun d => cross L A B b d ≠ 0

theorem mem_terms {L A B d : ℕ} {b : ℕ → ℤ} :
    d ∈ terms L A B b ↔ d ∈ L.divisors ∧ b d ≠ 0 ∧ ¬d ∣ A ∧ ¬d ∣ B := by
  rw [terms,mem_filter]
  by_cases h : d ∈ L.divisors
  · simp only [h,true_and,cross,(Nat.mem_divisors.mp h).1]
    split <;> tauto
  · simp [h]

theorem sparsity {L A B M D : ℕ} {b : ℕ → ℤ} (hL : L ≠ 0) (hb : Signed id D b)
    (hm : ∀ d ∈ L.divisors, ¬ d ∣ A → ¬ d ∣ B → M ≤ d) :
    (terms L A B b).card * M^2 ≤ D^2 * cap D ^ 3 := by
  let S := terms L A B b
  let T := L.divisors.filter (fun d => b d ≠ 0)
  have hsub : S ⊆ T := by
    intro d hd
    exact mem_filter.mpr ⟨(mem_terms.mp hd).1,(mem_terms.mp hd).2.1⟩
  have ht : ∀ d ∈ T, d.divisors.card ≤ cap D := by
    intro d hd
    obtain ⟨hdL,hne⟩ := mem_filter.mp hd
    have hp := Nat.pos_of_mem_divisors hdL
    exact cap_le hp ((active_bound id D b hb d hp hne).trans
      (Nat.mul_le_mul_right _ (show D ≤ 2*D by omega)))
  have htop : tops S ⊆ tops T := by
    intro d hd
    obtain ⟨hdS,htop⟩ := mem_filter.mp hd
    obtain ⟨_,_,hna,hnb⟩ := mem_terms.mp hdS
    refine mem_filter.mpr ⟨hsub hdS,?_⟩
    intro i hi hdi
    obtain ⟨hiL,hne⟩ := mem_filter.mp hi
    exact htop i (mem_terms.mpr ⟨hiL,hne,fun h => hna (hdi.trans h),
      fun h => hnb (hdi.trans h)⟩) hdi
  have hE := active_energy hL b hb T (filter_subset _ _)
    (fun d hd => by simp [T,hd]) ht
  have hs := card_by_tops S (fun d h => Nat.pos_of_mem_divisors (mem_terms.mp h).1)
    (cap D) (fun d h => ht d (hsub h))
  have hc : (tops S).card * M^2 ≤ D^2 * cap D ^ 2 := by
    calc
      _ = ∑ _d ∈ tops S, M^2 := by simp
      _ ≤ ∑ d ∈ tops S, d^2 := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hdL,_,ha,hb⟩ := mem_terms.mp (mem_filter.mp hd).1
        exact Nat.pow_le_pow_left (hm d hdL ha hb) _
      _ ≤ ∑ d ∈ tops T, d^2 := sum_le_sum_of_subset htop
      _ ≤ _ := hE
  calc
    _ ≤ ((tops S).card * cap D) * M^2 := Nat.mul_le_mul_right _ hs
    _ = ((tops S).card * M^2) * cap D := by ring
    _ ≤ (D^2 * cap D^2) * cap D := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

theorem prime_touch {m d : ℕ} {B : Finset ℕ}
    (hp : ∀ p ∈ B, Nat.Prime p) (hd : d ∣ m * ∏ p ∈ B, p)
    (hn : ¬ d ∣ m) : ∃ p ∈ B, p ∣ d := by
  by_contra! h
  have hc : d.Coprime (∏ p ∈ B, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hB =>
      ((hp _ hB).coprime_iff_not_dvd.mpr (h _ hB)).symm
  exact hn (hc.dvd_mul_right.mp hd)

theorem pair_scale {S P Q : ℕ} {B C : Finset ℕ}
    (hdis : Disjoint B C)
    (hB : ∀ p ∈ B, p.Prime ∧ P ≤ p) (hC : ∀ p ∈ C, p.Prime ∧ Q ≤ p) :
    let m := ∏ p ∈ B, p
    let n := ∏ p ∈ C, p
    ∀ d ∈ (S*m*n).divisors, ¬d ∣ S*m → ¬d ∣ S*n → P*Q ≤ d := by
  intro m n
  intro d hd hdm hdn
  have hd' := (Nat.mem_divisors.mp hd).1
  obtain ⟨p,hp,hpd⟩ := prime_touch (fun p hp => (hB p hp).1)
    (show d ∣ S*n*m by rwa [mul_right_comm]) hdn
  obtain ⟨q,hq,hqd⟩ := prime_touch (fun q hq => (hC q hq).1) hd' hdm
  have hco : p.Coprime q := (Nat.coprime_primes (hB p hp).1 (hC q hq).1).mpr
    (by rintro rfl; exact disjoint_left.mp hdis hp hq)
  exact (Nat.mul_le_mul (hB p hp).2 (hC q hq).2).trans
    (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) (hco.mul_dvd_of_dvd_of_dvd hpd hqd))

theorem pair_bound {S P Q D : ℕ} {B C : Finset ℕ} {b : ℕ → ℤ}
    (hs : S ≠ 0) (hdis : Disjoint B C)
    (hB : ∀ p ∈ B, p.Prime ∧ P ≤ p) (hC : ∀ p ∈ C, p.Prime ∧ Q ≤ p)
    (hb : Signed id D b) :
    let m := ∏ p ∈ B, p
    let n := ∏ p ∈ C, p
    (terms (S*m*n) (S*m) (S*n) b).card * (P*Q)^2 ≤ D^2 * cap D ^ 3 := by
  intro m n
  have hm : m ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hB p hp).1.ne_zero
  have hn : n ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hC p hp).1.ne_zero
  refine sparsity (mul_ne_zero (mul_ne_zero hs hm) hn) hb ?_
  exact pair_scale hdis hB hC

end Observation.Projection
