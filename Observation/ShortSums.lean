module

public import Observation.Growth

@[expose] public section


/-! Finite sums of the floor budgets for blocks of width Y. -/
namespace Observation.Short
open Finset

theorem harmonic (U : ℕ) :
    (∑ i ∈ Icc 1 U, 1 / (i:ℝ)) ≤ 1 + Real.log U := by
  induction U with
  | zero => norm_num
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    by_cases hn : n = 0
    · subst n
      norm_num
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have hm := Real.log_le_sub_one_of_pos
      (show 0 < (n:ℝ) / (n+1) by positivity)
    rw [Real.log_div hn'.ne' (by positivity)] at hm
    have he : (n:ℝ) / (n+1) - 1 = -(1/(n+1)) := by
      field_simp; ring
    rw [he] at hm
    push_cast
    linarith

theorem single_sum (D T Y U : ℕ) (hy : 0 < Y) :
    (↑(∑ i ∈ Icc 1 U, 8*D*T^2/(i*Y) : ℕ) : ℝ) ≤
      8*D*(T:ℝ)^2 / (Y:ℝ) * (1 + Real.log U) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic U)
    (by positivity : 0 ≤ 8*D*(T:ℝ)^2/(Y:ℝ)))
  rw [Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro i hi
  have hp : 0 < i := (mem_Icc.mp hi).1
  refine Nat.cast_div_le.trans ?_
  push_cast
  field_simp
  exact le_rfl

theorem pair_sum (D T Y U : ℕ) (hy : 0 < Y) :
    (↑(∑ i ∈ Icc 1 U, ∑ j ∈ Icc 1 U,
      D^2*T^3/((i*Y)*(j*Y))^2 : ℕ) : ℝ) ≤
    (D:ℝ)^2*T^3/(Y:ℝ)^4 * (1 + Real.log U)^2 := by
  have hp : 0 ≤ ∑ i ∈ Icc 1 U, 1 / (i:ℝ) :=
    sum_nonneg fun _ _ => by positivity
  have hsq := pow_le_pow_left₀ hp (harmonic U) 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsq
    (by positivity : 0 ≤ (D:ℝ)^2*T^3/(Y:ℝ)^4))
  rw [pow_two (∑ i ∈ Icc 1 U, 1/(i:ℝ)),
    sum_mul, mul_sum, Nat.cast_sum]
  apply sum_le_sum
  intro i hi
  rw [Nat.cast_sum, mul_sum, mul_sum]
  apply sum_le_sum
  intro j hj
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
  have hiy : 0 < (i:ℝ) := by linarith
  have hjy : 0 < (j:ℝ) := by linarith
  refine Nat.cast_div_le.trans ?_
  push_cast
  have hbase : (i:ℝ)*j ≤ ((i:ℝ)*j)^2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hi' hj')
  calc
    _ ≤ (D:ℝ)^2*T^3 / (i*j*(Y:ℝ)^4) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [show ((i:ℝ)*Y*(j*Y))^2 = (i*j : ℝ)^2*Y^4 by ring]
      exact mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = _ := by field_simp

theorem bits (U : ℕ) (hu : 0 < U) :
    ((Nat.log 2 U+1:ℕ):ℝ) ≤ 3*(1+Real.log U) := by
  have hh : (2:ℝ)^Nat.log 2 U ≤ U := by exact_mod_cast Nat.pow_log_le_self 2 hu.ne'
  have hm := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hm
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h₂
  have hlog : (1:ℝ)/2 ≤ Real.log 2 := by linarith
  push_cast
  nlinarith [Real.log_natCast_nonneg U, Nat.cast_nonneg (α:=ℝ) (Nat.log 2 U)]

end Observation.Short
