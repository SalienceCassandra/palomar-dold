module

public import Observation.Single
public import Observation.Sparse

@[expose] public section


/-! # Support of a one-block restriction after mixed coefficients vanish

The two partial sums for each prime recover both its linear coefficient
and its quadratic coefficient, including cancellation of the two terms.
-/
namespace Observation.Short
open Finset Prefix Single Sparse

private theorem decompose_single {S d : ℕ} {B : Finset ℕ} {b : ℕ → ℤ}
    (hb : ∀ p ∈ B, p.Prime ∧ S.Coprime p)
    (h0 : ∀ v ∈ S.divisors, word id b v = 0)
    (hmix : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → ∀ n, p*q ∣ n → b n = 0)
    (hd : d ∈ (S*(∏ p ∈ B,p)^2).divisors) (hn : b d ≠ 0) :
    ∃ p ∈ B, ∃ u ∈ S.divisors, d = u*p ∨ d = u*p^2 := by
  let M := ∏ p ∈ B, p
  have hSM : S.Coprime M := Nat.coprime_prod_right_iff.mpr fun p hp => (hb p hp).2
  let u := d.gcd S
  let z := d.gcd (M^2)
  have hz : z ∣ M^2 := Nat.gcd_dvd_right _ _
  have hzd : z ∣ d := Nat.gcd_dvd_left _ _
  have hu : u ∈ S.divisors := Nat.mem_divisors.mpr
    ⟨Nat.gcd_dvd_right _ _,left_ne_zero_of_mul (Nat.mem_divisors.mp hd).2⟩
  have he : d = u*z :=
    ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (hSM.pow_right 2)).mpr
      (Nat.mem_divisors.mp hd).1).symm
  have hne : z ≠ 1 := by
    intro hz1
    have hds : d ∈ S.divisors := (show u = d by simpa [hz1] using he.symm) ▸ hu
    have hpos := Nat.pos_of_mem_divisors hd
    have h := inversion id b d hpos
    have hzero : (d : ℤ) * b d = 0 := h.trans (sum_eq_zero fun v hv => by
      rw [h0 v (Nat.divisors_subset_of_dvd (Nat.mem_divisors.mp hds).2
        (Nat.mem_divisors.mp hds).1 hv),mul_zero])
    exact hn ((mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hpos.ne'))
  obtain ⟨p,hp,hpz⟩ := Nat.exists_prime_and_dvd hne
  have hpB : p ∈ B := by
    by_contra h
    have hc : p.Coprime M := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hp (hb q hq).1).mpr ?_
      rintro rfl
      contradiction
    exact hp.coprime_iff_not_dvd.mp (hc.pow_right 2) (hpz.trans hz)
  have hc : z.Coprime (∏ q ∈ B.erase p, q) := by
    refine Nat.coprime_prod_right_iff.mpr fun q hq => Nat.Coprime.symm ?_
    obtain ⟨hqp,hqB⟩ := mem_erase.mp hq
    have hq' := (hb q hqB).1
    refine hq'.coprime_iff_not_dvd.mpr fun hqz => hn (hmix p hpB q hqB (Ne.symm hqp) d ?_)
    exact ((Nat.coprime_primes hp hq').mpr (Ne.symm hqp)).mul_dvd_of_dvd_of_dvd
      (hpz.trans hzd) (hqz.trans hzd)
  have hz' : z ∣ p^2 := by
    apply (hc.pow_right 2).dvd_of_dvd_mul_right
    rw [←mul_pow,mul_prod_erase B (fun q => q) hpB]
    exact hz
  obtain ⟨k,hk,hzk⟩ := (Nat.dvd_prime_pow hp).mp hz'
  refine ⟨p,hpB,u,hu,?_⟩
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact (hne (by simpa using hzk)).elim
  · exact Or.inl (by simpa [hzk] using he)
  · exact Or.inr (by simpa [hzk] using he)

private theorem seen_interaction {b : ℕ → ℤ} {p u d : ℕ}
    (hp : 0 < p) (hu : 0 < u) (h : d = u*p ∨ d = u*p^2) (hn : b d ≠ 0) :
    interaction b 1 p u ≠ 0 ∨ interaction b 2 p u ≠ 0 := by
  by_contra! hx
  obtain ⟨h1,h2⟩ := hx
  have ha : ((u*p:ℕ):ℤ) * b (u*p) = 0 := by simpa [interaction] using h1
  have hb : ((u*p^2:ℕ):ℤ) * b (u*p^2) = 0 := by
    have hs : interaction b 2 p u = interaction b 1 p u +
        ((u*p^2:ℕ):ℤ) * b (u*p^2) := sum_range_succ _ 1
    rw [h1,h2,zero_add] at hs
    exact hs.symm
  apply hn
  rcases h with rfl|rfl
  · exact (mul_eq_zero.mp ha).resolve_left (by positivity)
  · exact (mul_eq_zero.mp hb).resolve_left (by positivity)

/-- At most two possible terms per visible pair of a prime and a small divisor.
Each of the two interaction levels obeys the same independent energy bound. -/
theorem single_support {S P D : ℕ} {B : Finset ℕ} {b : ℕ → ℤ}
    (hP : 0 < P) (hS : S ≠ 0)
    (hb : ∀ p ∈ B, p.Prime ∧ S.Coprime p) (hl : ∀ p ∈ B, P ≤ p)
    (hs : Signed id D b) (h0 : ∀ v ∈ S.divisors, word id b v = 0)
    (hmix : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → ∀ n, p*q ∣ n → b n = 0) :
    ((S*(∏ p ∈ B,p)^2).divisors.filter fun d => b d ≠ 0).card ≤
      8*D*cap D^2 / P := by
  let A (j p : ℕ) := S.divisors.filter (fun u => interaction b j p u ≠ 0)
  have hA (j : ℕ) : P * (∑ p ∈ B, (A j p).card) ≤ 2 * D * cap D^2 := by
    refine interaction_bound hS B hb hl hs (additive_of_no_mixed hb h0 hmix j) ?_
    intro p hpb u hu k _ hn
    have hd := mul_pos (Nat.pos_of_mem_divisors hu) (pow_pos (hb p hpb).1.pos (k+1))
    have hh : u*p^(k+1) ≤ D * (u*p^(k+1)).divisors.card :=
      active_bound id D b hs _ hd hn
    exact (card_le_card (Nat.divisors_subset_of_dvd hd.ne' (dvd_mul_right u _))).trans
      (cap_le hd (hh.trans (Nat.mul_le_mul_right _ (show D ≤ 2*D by omega))))
  let T (p : ℕ) := A 1 p ∪ A 2 p
  let F (p : ℕ) := (T p).image (· * p) ∪ (T p).image (· * p^2)
  have hF : ((S*(∏ p ∈ B,p)^2).divisors.filter fun d => b d ≠ 0) ⊆ B.biUnion F := by
    intro d hd
    obtain ⟨hd,hn⟩ := mem_filter.mp hd
    obtain ⟨p,hp,u,hu,he⟩ := decompose_single hb h0 hmix hd hn
    have ht : u ∈ T p := by
      apply mem_union.mpr
      exact (seen_interaction (hb p hp).1.pos (Nat.pos_of_mem_divisors hu) he hn).imp
        (fun h => mem_filter.mpr ⟨hu,h⟩) (fun h => mem_filter.mpr ⟨hu,h⟩)
    exact mem_biUnion.mpr ⟨p,hp,mem_union.mpr (he.imp
      (fun h => mem_image.mpr ⟨u,ht,h.symm⟩) (fun h => mem_image.mpr ⟨u,ht,h.symm⟩))⟩
  have hcard (p : ℕ) : (F p).card ≤ 2 * ((A 1 p).card + (A 2 p).card) := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (card_union_le _ _)) (card_image_le.trans (card_union_le _ _)))
  refine (card_le_card hF).trans (card_biUnion_le.trans ((sum_le_sum fun p _ => hcard p).trans ?_))
  rw [←mul_sum,sum_add_distrib,Nat.le_div_iff_mul_le hP,mul_comm _ P,← mul_assoc,
    mul_comm P 2,mul_assoc,mul_add]
  nlinarith [hA 1,hA 2]

end Observation.Short
