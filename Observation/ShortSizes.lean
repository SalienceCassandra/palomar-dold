module

public import Observation.PrimeProduct
public import Observation.ShortBlocks
public import Observation.ShortFactors

@[expose] public section


/-! Size and membership estimates for the bounded observation grids. -/
namespace Observation.Short
open Finset

theorem block_product {U Y i : ℕ} (hu : 0 < U) (hy : 0 < Y)
    {B : Finset ℕ} (hs : B ⊆ block U Y i) :
    (∏ p ∈ B, p) ≤ U^Y := by
  have hc := (card_le_card hs).trans (block_card U Y i hy)
  refine le_trans ?_ (Nat.pow_le_pow_right hu hc)
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp =>
    (block_mem (hs hp)).2.2.1

theorem pair_size {U Y i j bit : ℕ} (hu : 0 < U) (hy : 0 < Y) :
    Period.small U Y * (∏ p ∈ left U Y i bit, p) * (∏ p ∈ right U Y j bit,p) ≤ U^(3*Y) := by
  rw [show 3*Y=Y+Y+Y by omega,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (small_upper Y hu)
    (block_product hu hy (left_subset U Y i bit))) (block_product hu hy (right_subset U Y j bit))

theorem single_size {U Y i : ℕ} (hu : 0 < U) (hy : 0 < Y) :
    Period.small U Y * (∏ p ∈ block U Y i,p)^2 ≤ U^(3*Y) := by
  have hb := block_product (i:=i) hu hy (Subset.refl _)
  rw [sq,show 3*Y=Y+(Y+Y) by omega,pow_add,pow_add]
  exact Nat.mul_le_mul (small_upper Y hu) (Nat.mul_le_mul hb hb)

private theorem avoids {U Y i j p : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ block U Y i) (hB : B ⊆ block U Y j)
    (hd : Disjoint A B) (hp : p ∈ A) : ¬ p ∣ Period.small U Y * ∏ r ∈ B,r := by
  obtain ⟨hpr,hpy,_⟩ := block_mem (hA hp)
  intro h
  rcases hpr.dvd_mul.mp h with h|h
  · exact (hpr.coprime_iff_not_dvd.mp (Period.small_coprime U Y p hpr hpy)) h
  obtain ⟨r,hr,hpr'⟩ := (hpr.dividesProduct (fun n : ℕ => n)).mp h
  have he : p = r := (Nat.prime_dvd_prime_iff_eq hpr (block_mem (hB hr)).1).mp hpr'
  exact disjoint_left.mp hd hp (he.symm ▸ hr)

theorem mixed_mem {U Y i j bit p q u : ℕ} (hu : u ∣ Period.small U Y)
    (hp : p ∈ left U Y i bit) (hq : q ∈ right U Y j bit) :
    let S := Period.small U Y
    let m := ∏ r ∈ left U Y i bit,r
    let n := ∏ r ∈ right U Y j bit,r
    u*p*q ∣ S*m*n ∧ ¬u*p*q ∣ S*m ∧ ¬u*p*q ∣ S*n := by
  intro S m n
  have hl := left_subset U Y i bit
  have hr := right_subset U Y j bit
  have hd := cuts_disjoint U Y i j bit
  have hpm : p ∣ m := dvd_prod_of_mem (fun r : ℕ => r) hp
  have hqn : q ∣ n := dvd_prod_of_mem (fun r : ℕ => r) hq
  refine ⟨mul_dvd_mul (mul_dvd_mul hu hpm) hqn,?_,?_⟩
  · exact fun h => avoids hr hl hd.symm hq ((dvd_mul_left q _).trans h)
  · exact fun h => avoids hl hr hd hp (((dvd_mul_left p u).trans (dvd_mul_right _ q)).trans h)

end Observation.Short
