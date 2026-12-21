module

public import Observation.Growth
public import Observation.Sparse
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Absorb the simultaneous index and sampling costs. The auxiliary
power V = D^(ε/24) eventually dominates the divisor cap and all constants.
Use Y just above the cube root of the largest possible active index. -/
namespace Observation.Short
open Filter

private theorem bound_sum (A T Y K R V : ℝ) (hA : 0 < A) (ht : 0 ≤ T)
    (_hk : 0 ≤ K) (hr : 0 ≤ R) (hv : 1665 ≤ V)
    (htv : T ≤ V) (hY : A ≤ Y) (hK : K ≤ 4*V^5) (hR : R ≤ 2*V^2) :
    A^2*V^12 + K*(8*(2*A^3)*T^2/Y*R + 12*R*((2*A^3)^2*T^3/Y^4*R^2))
      ≤ A^2*V^24 := by
  have hv0 : 0 < V := by linarith
  have hv1 : 1 ≤ V := by linarith
  have hY0 : 0 < Y := hA.trans_le hY
  calc
    _ ≤ A^2*V^12 + 4*V^5 * (8*(2*A^3)*V^2/A*(2*V^2) +
         12*(2*V^2)*((2*A^3)^2*V^3/A^4*(2*V^2)^2)) := by gcongr
    _ = A^2*V^12 + 128*A^2*V^9 + 1536*A^2*V^14 := by field_simp; ring
    _ ≤ A^2*V^14 + 128*A^2*V^14 + 1536*A^2*V^14 := by
      gcongr <;> first | exact hv1 | norm_num
    _ = 1665*(A^2*V^14) := by ring
    _ ≤ V*(A^2*V^14) := by gcongr
    _ = A^2*V^15 := by ring
    _ ≤ A^2*V^24 := by gcongr <;> first | exact hv1 | norm_num

private theorem cap_small (k : ℕ) : ∃ C : ℕ, 0 < C ∧
    ∀ D : ℕ, 1 ≤ D → Sparse.cap (2*D)^k ≤ C*D := by
  obtain ⟨C,hC,h⟩ := Sparse.cap_small k
  exact ⟨C*2,by positivity,fun D hd => by rw [mul_assoc]; exact h _ (by omega)⟩

private theorem log_bound (D T : ℕ) (hd : 24 ≤ D) (ht : T ≤ D)
    (η : ℝ) (he : 0 < η) (hc : 5/η ≤ (D:ℝ)^η) :
    let U := 2*D*T
    Real.log (((U+1)*(2*U+1):ℕ):ℝ) ≤ ((D:ℝ)^η)^2 := by
  intro U
  have hu : U ≤ 2*(D*D) := by
    dsimp [U]
    rw [mul_assoc]
    gcongr
  have h1 : 1 ≤ D*D := one_le_mul_of_one_le_of_one_le (by omega) (by omega)
  have hb : (U+1)*(2*U+1) ≤ D^5 := by
    calc
      _ ≤ (4*(D*D))*(6*(D*D)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 24*D^4 := by ring
      _ ≤ D*D^4 := Nat.mul_le_mul_right _ hd
      _ = _ := by ring
  have hd' : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  calc
    _ ≤ Real.log ((D:ℝ)^5) := Real.log_le_log (by positivity) (by exact_mod_cast hb)
    _ = 5 * Real.log D := by rw [Real.log_pow]; norm_num
    _ ≤ (5/η)*(D:ℝ)^η := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he, Real.rpow_def_of_pos hd']
      linarith [Real.add_one_le_exp (Real.log D * η)]
    _ ≤ ((D:ℝ)^η)^2 := by rw [sq]; gcongr

private theorem cube (x : ℝ) (hx : 0 ≤ x) : (x^((1:ℝ)/3))^3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem scale_bounds (D T : ℕ) (hd : 1 ≤ D) (ht : 1 ≤ T) (V : ℝ)
    (hv : 1665 ≤ V) (htv : (T:ℝ) ≤ V) :
    let U := 2*D*T
    let Y := ⌈(U:ℝ)^((1:ℝ)/3)⌉₊ + 1
    let A := (D:ℝ)^((1:ℝ)/3)
    U < Y^3 ∧ A ≤ Y ∧ (Y:ℝ) ≤ 4*A*V := by
  intro U Y A
  have hd1 : (1:ℝ) ≤ D := by exact_mod_cast hd
  have ht1 : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hv1 : 1 ≤ V := by linarith
  have ha : 1 ≤ A := Real.one_le_rpow hd1 (by norm_num)
  have hv0 : 0 < V := by linarith
  have ha0 : 0 < A := by linarith
  have hav : 1 ≤ A*V := one_le_mul_of_one_le_of_one_le ha hv1
  have he : A^3 = (D:ℝ) := cube _ (Nat.cast_nonneg _)
  have hu : (U:ℝ) = 2 * A^3 * T := by rw [he]; simp [U]
  let W := (U:ℝ)^((1:ℝ)/3)
  have hw : 0 ≤ W := by dsimp [W]; positivity
  have hw3 : W^3 = (U:ℝ) := cube _ (Nat.cast_nonneg _)
  have hwY : W < (Y:ℝ) := by
    change W < ((⌈W⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil W]
  have hc : W ≤ 2*A*V := by
    apply (pow_le_pow_iff_left₀ hw (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
    rw [hw3,hu]
    calc
      _ ≤ 2*A^3*V := by gcongr
      _ ≤ 2*A^3*V^3 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa using (pow_le_pow_right₀ hv1 (by decide : 1 ≤ 3))
      _ ≤ (2*A*V)^3 := by nlinarith [show 0 ≤ A^3*V^3 by positivity]
  refine ⟨?_,?_,?_⟩
  · have hwlt := pow_lt_pow_left₀ hwY hw (by decide : (3:ℕ) ≠ 0)
    rw [hw3] at hwlt
    exact_mod_cast hwlt
  · apply le_trans _ hwY.le
    apply (pow_le_pow_iff_left₀ ha0.le hw (by decide : (3:ℕ) ≠ 0)).mp
    rw [hw3,hu]
    have := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 2*A^3)
    linarith [show 0 ≤ A^3 by positivity]
  · change ((⌈W⌉₊ + 1 : ℕ) : ℝ) ≤ _
    push_cast
    linarith [Nat.ceil_lt_add_one hw]

private theorem height (A V L Y : ℝ) (ha : 0 < A) (hy : 0 ≤ Y) (hv : 1665 ≤ V)
    (hl : L ≤ V^2) (hY : Y ≤ 4*A*V) : 3*Y*L ≤ A*V^24 := by
  have hv0 : 0 < V := by linarith
  have hv1 : 1 ≤ V := by linarith
  calc
    _ ≤ 3*Y*V^2 := by gcongr
    _ ≤ 3*(4*A*V)*V^2 := by gcongr
    _ = 12*(A*V^3) := by ring
    _ ≤ V*(A*V^3) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = A*V^4 := by ring
    _ ≤ A*V^24 := by gcongr <;> first | exact hv1 | norm_num


private theorem K_bound (V L T : ℝ) (hv : 1665 ≤ V)
    (hl : 0 ≤ L) (ht : 0 ≤ T) (hlv : L ≤ V^2) (htv : T ≤ V) :
    (⌈(2*L+1)*T^3⌉₊:ℝ) ≤ 4*V^5 := by
  have hv1 : 1 ≤ V := by linarith
  have hv0 : 0 < V := by linarith
  calc
    _ ≤ (2*L+1)*T^3+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2*L+1)*T^3)).le
    _ ≤ (2*V^2+V^2)*V^3+V^5 := by
      have h2 := one_le_pow₀ hv1 (n:=2)
      have h5 := one_le_pow₀ hv1 (n:=5)
      exact add_le_add (mul_le_mul (by linarith) (by gcongr) (by positivity) (by positivity)) h5
    _ = _ := by ring

/-- Simultaneous absorption of the costs over all prime blocks, all pairs
and all bit cuts, leaving the index horizon at exponent one third. -/
theorem absorb (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop,
      let X := 2*D
      let T := Sparse.cap X
      let U := X*T
      let Y := ⌈(U:ℝ)^((1:ℝ)/3)⌉₊ + 1
      let K := ⌈(2*Real.log (((U+1)*(2*U+1):ℕ):ℝ)+1)*(T:ℝ)^3⌉₊
      let R := 1 + Real.log U
      U < Y^3 ∧ (3:ℝ)*Y*Real.log U ≤ (D:ℝ)^(1/3+ε) ∧
      (D:ℝ)^(2/3+ε/2) + K*(8*(X:ℝ)*T^2/Y*R + 12*R*((X:ℝ)^2*T^3/(Y:ℝ)^4*R^2))
        ≤ (D:ℝ)^(2/3+ε) := by
  let η := ε/24
  have hη : 0 < η := by dsimp [η]; positivity
  have hg : Tendsto (fun D : ℕ => (D:ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 24,
    Growth.subpower (fun D => Sparse.cap (2*D)) cap_small η hη,
    Growth.subpower (fun D => Sparse.cap (2*D)) cap_small 1 one_pos,
    hg.eventually (eventually_ge_atTop 1665),hg.eventually (eventually_ge_atTop (5/η))]
    with D hd ht hd' hv hc
  intro X T U Y K R
  let V := (D:ℝ)^η
  let A := (D:ℝ)^((1:ℝ)/3)
  have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  have ha : 0 < A := by dsimp [A]; positivity
  have hv' : 1665 ≤ V := hv
  have ht' : (T:ℝ) ≤ V := ht
  rw [Real.rpow_one] at hd'
  have htD : T ≤ D := by exact_mod_cast hd'
  have ht1 : 1 ≤ T := Sparse.cap_pos (by dsimp [X]; omega)
  have hu : 0 < U := by dsimp [U,X]; exact Nat.mul_pos (by omega) ht1
  obtain ⟨hs,hY,hY'⟩ := scale_bounds D T (by omega) ht1 V hv' ht'
  have hl : Real.log (((U+1)*(2*U+1):ℕ):ℝ) ≤ V^2 :=
    log_bound D T hd htD η hη hc
  have hlog : Real.log U ≤ V^2 := by
    apply le_trans _ hl
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show U ≤ (U+1)*(2*U+1) from
      (Nat.le_succ U).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hk : (K:ℝ) ≤ 4*V^5 := K_bound V _ _ hv' (Real.log_natCast_nonneg _) (Nat.cast_nonneg _) hl ht'
  have hr : R ≤ 2*V^2 := by dsimp [R]; linarith only [hlog,one_le_pow₀ (show (1:ℝ) ≤ V from by linarith only [hv']) (n:=2)]
  have hr' : 0 ≤ R := add_nonneg zero_le_one (Real.log_natCast_nonneg _)
  have he1 : V^24 = (D:ℝ)^ε := by
    dsimp [V]
    rw [← Real.rpow_mul_natCast hp.le,show η*((24:ℕ):ℝ) = ε by dsimp [η]; norm_num]
  have he2 : V^12 = (D:ℝ)^(ε/2) := by
    dsimp [V]
    rw [← Real.rpow_mul_natCast hp.le,show η*((12:ℕ):ℝ) = ε/2 by dsimp [η]; ring]
  have he3 : A^2 = (D:ℝ)^((2:ℝ)/3) := by
    dsimp [A]
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  refine ⟨hs,?_,?_⟩
  · rw [Real.rpow_add hp,← he1]
    exact height A V _ Y ha (by positivity) hv' hlog hY'
  · have he4 : (X:ℝ) = 2*A^3 := by rw [show A^3 = (D:ℝ) from cube _ hp.le]; simp [X]
    rw [Real.rpow_add hp,Real.rpow_add hp,← he1,← he2,← he3,he4]
    exact bound_sum A T Y K R V ha (by positivity) (by positivity) hr' hv' ht' hY hk hr

end Observation.Short
