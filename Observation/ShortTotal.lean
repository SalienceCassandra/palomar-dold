module

public import Observation.ShortSums
public import Observation.Sparse

@[expose] public section


/-! Summing the single-block and binary-cut pair budgets at every scale. -/
namespace Observation.Short
open Finset

def singleMass (D Y i : ℕ) := 8*D*Sparse.cap D^2/(i*Y)
def pairMass (D Y i j : ℕ) := D^2*Sparse.cap D^3 / ((i*Y)*(j*Y))^2

def total (D Y U K : ℕ) :=
  (∑ i ∈ Icc 1 U, K*singleMass D Y i) +
  ∑ _bit ∈ range (Nat.log 2 U + 1), ∑ i ∈ Icc 1 U,
    ∑ j ∈ Icc 1 U, 4*(K*pairMass D Y i j)

theorem total_le (D Y U K : ℕ) (hy : 0<Y) (hu : 0<U) :
    let T := Sparse.cap D
    let R := 1+Real.log U
    (total D Y U K : ℝ) ≤ (K:ℝ)*(8*(D:ℝ)*(T:ℝ)^2/(Y:ℝ)*R +
      12*R*((D:ℝ)^2*(T:ℝ)^3/(Y:ℝ)^4*R^2)) := by
  intro T R
  let A := ∑ i ∈ Icc 1 U, singleMass D Y i
  let B := ∑ i ∈ Icc 1 U, ∑ j ∈ Icc 1 U, pairMass D Y i j
  have he : total D Y U K = K*A + (Nat.log 2 U + 1)*(4*(K*B)) := by
    simp only [total,A,B,← mul_sum,sum_const,card_range,smul_eq_mul]
    ac_rfl
  have ha : (A:ℝ) ≤ 8*(D:ℝ)*(T:ℝ)^2/(Y:ℝ)*R := single_sum D T Y U hy
  have hb : (B:ℝ) ≤ (D:ℝ)^2*(T:ℝ)^3/(Y:ℝ)^4*R^2 := pair_sum D T Y U hy
  have hc : ((Nat.log 2 U+1:ℕ):ℝ) ≤ 3*R := bits U hu
  have hr : 0 ≤ R := add_nonneg zero_le_one (Real.log_natCast_nonneg U)
  rw [he,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  calc
    _ ≤ (K:ℝ)*(8*(D:ℝ)*(T:ℝ)^2/(Y:ℝ)*R) +
        3*R*(4*(K*((D:ℝ)^2*(T:ℝ)^3/(Y:ℝ)^4*R^2))) := by
      apply add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
      exact mul_le_mul hc (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

end Observation.Short
