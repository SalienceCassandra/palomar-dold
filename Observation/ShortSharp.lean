module

public import Observation.ShortDesign
public import Observation.Limits

@[expose] public section

/-! Joint optimality for a single design sequence, including the actual
maximum index. No threshold-dependent choice of asymptotic sequence. -/
noncomputable section
namespace Observation.Short
open Finset Family Filter
open scoped Topology

def last (A : Finset ℕ) := A.sup id
def score (A : Finset ℕ) := max (A.card:ℝ) ((Real.log (last A))^2)

theorem last_le {A : Finset ℕ} (n : ℕ) (hn : n ∈ A) : n ≤ last A :=
  le_sup (f:=id) hn

theorem height_bound {A : Finset ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n ∈ A, Real.log n ≤ r) : Real.log (last A) ≤ r := by
  rcases A.eq_empty_or_nonempty with hz|ha
  · simpa [hz,last]
  obtain ⟨n,hn,hv⟩ := exists_mem_eq_sup A ha id
  unfold last
  rw [hv]
  exact h n hn

theorem on_fixed {D q H : ℕ} (f : Fin q → ℕ) (h : ∀ i, f i ≤ H) :
    Horizon.OnFlat (D:=D) H (Queries.fixed (Fin (2*D+1)) f) := by
  induction q with
  | zero => simp [Queries.fixed,Horizon.OnFlat]
  | succ q ih =>
    rw [Queries.fixed,Horizon.OnFlat]
    exact ⟨h 0,ih _ (fun i => h i.succ)⟩

theorem tree {D : ℕ} {A : Finset ℕ} (ha : Distinguishes D A) :
    ∃ p : Horizon.Tree D A.card, Horizon.Recovers p ∧ Horizon.OnFlat (last A) p := by
  let e := A.equivFin.symm
  let f := fun i => (e i).val
  refine ⟨Queries.fixed _ f,?_,on_fixed f (fun i => last_le _ (e i).property)⟩
  intro x y he
  apply ha.2
  intro n hn
  obtain ⟨j,hj⟩ := e.surjective ⟨n,hn⟩
  have hw : f j = n := congrArg Subtype.val hj
  rw [← hw]
  apply (letter_eq x y _).mp
  simpa only [Queries.transcript_fixed] using congrFun he j

theorem lower (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ A : Finset ℕ, Distinguishes D A →
      (D:ℝ)^(2/3-ε) ≤ A.card ∧
      ((A.card:ℝ) ≤ (D:ℝ)^(2/3+ε/2) → (D:ℝ)^(1/3-ε) ≤ Real.log (last A)) := by
  filter_upwards [eventually_gt_atTop 0, Horizon.one_third ε he,
    lower_depth false (2/3-ε) (by simp [exponent]; linarith)] with D hd hh hl
  intro A ha
  obtain ⟨p,hp,hm⟩ := tree ha
  have hc := hl A.card ⟨p,hp⟩
  have hpos : 0 < (A.card:ℝ) := (Real.rpow_pos_of_pos (by positivity) _).trans_le hc
  obtain ⟨n,hn⟩ := card_pos.mp (by exact_mod_cast hpos : 0 < A.card)
  exact ⟨hc,fun hq => hh p hp hq _ ((ha.1 n hn).trans_le (last_le n hn)) hm⟩

/-- A finite minimizer exists, even though the query menu is infinite. -/
theorem minimizer {D : ℕ} {B : Finset ℕ} (hb : Distinguishes D B) :
    ∃ A : Finset ℕ, Distinguishes D A ∧
      ∀ C : Finset ℕ, Distinguishes D C → score A ≤ score C := by
  classical
  let N := ⌈Real.exp (Real.sqrt (score B))⌉₊
  let pool := ((Icc 1 N).powerset).filter (Distinguishes D)
  have entry (C : Finset ℕ) (hc : Distinguishes D C) (h : score C ≤ score B) :
      C ∈ pool := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hc⟩
    intro n hn
    have hp := hc.1 n hn
    have hl := Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (last_le n hn))
    have hs : (Real.log (last C))^2 ≤ score B := (le_max_right (C.card:ℝ) _).trans h
    have hl' := (Real.sqrt_le_sqrt hs)
    rw [Real.sqrt_sq (Real.log_natCast_nonneg _)] at hl'
    have hh := Real.exp_le_exp.mpr (hl.trans hl')
    rw [Real.exp_log (Nat.cast_pos.mpr hp)] at hh
    exact mem_Icc.mpr ⟨hp,Nat.cast_le.mp (hh.trans (Nat.le_ceil _))⟩
  have hmem := entry B hb le_rfl
  obtain ⟨A,hA,hmin⟩ := exists_min_image pool score ⟨B,hmem⟩
  refine ⟨A,(mem_filter.mp hA).2,?_⟩
  intro C hc
  rcases le_total (score C) (score B) with he|he
  · exact hmin C (entry C hc he)
  exact (hmin B hmem).trans he

def Best (D : ℕ) (A : Finset ℕ) := Distinguishes D A ∧
    ∀ C : Finset ℕ, Distinguishes D C → score A ≤ score C

theorem exists_best (D : ℕ) : ∃ A, Best D A := by
  apply minimizer (B:=Icc 1 (2*D))
  refine ⟨fun n hn => (mem_Icc.mp hn).1,?_⟩
  intro x y he
  apply prefix_inj
  funext i
  exact (letter_eq x y _).mpr (he _ (mem_Icc.mpr ⟨by omega,by omega⟩))

theorem balanced (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ A : Finset ℕ, Best D A →
      ((D:ℝ)^(2/3-ε) ≤ A.card ∧ (A.card:ℝ) ≤ (D:ℝ)^(2/3+ε)) ∧
      ((D:ℝ)^(1/3-ε) ≤ Real.log (last A) ∧ Real.log (last A) ≤ (D:ℝ)^(1/3+ε)) := by
  filter_upwards [eventually_gt_atTop 0, upper (ε/4) (by positivity),lower ε he]
    with D hd hu hl
  intro A ha
  have hd0 : (0:ℝ) < D := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ D := by exact_mod_cast hd
  obtain ⟨B,hb,hc,hh⟩ := hu
  have hscore : score A ≤ (D:ℝ)^(2/3+ε/2) := by
    refine (ha.2 B hb).trans (max_le (hc.trans ?_) ?_)
    · exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
    · calc
        _ ≤ ((D:ℝ)^(1/3+ε/4))^2 := pow_le_pow_left₀ (Real.log_natCast_nonneg _)
            (height_bound (by positivity) hh) 2
        _ = _ := by rw [sq, ← Real.rpow_add hd0]; congr 1; ring
  obtain ⟨hq,h₂⟩ := max_le_iff.mp hscore
  obtain ⟨hql,hr⟩ := hl _ ha.1
  refine ⟨⟨hql,hq.trans (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith))⟩,hr hq,?_⟩
  have hp : 0 ≤ (D:ℝ)^(1/3+ε) := by positivity
  have hs : (Real.log (last A))^2 ≤ ((D:ℝ)^(1/3+ε))^2 := by
    rw [sq ((D:ℝ)^_), ← Real.rpow_add hd0]
    exact h₂.trans (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith))
  nlinarith

/-- One choice of menus for *all* D that minimizes a joint score and
attains both exponents. The horizon is the maximum of the selected indices. -/
theorem simultaneous :
    ∃ A : ℕ → Finset ℕ, (∀ D, Best D (A D)) ∧
      Universe.HasExponent (fun D => (A D).card) (2/3) ∧
      Universe.HasExponent (fun D => Real.log (last (A D))) (1/3) := by
  choose A hA using exists_best
  refine ⟨A,hA,Universe.normalized ?_,Universe.normalized ?_⟩
  · exact fun ε he => (balanced ε he).mono (fun D h => (h _ (hA D)).1)
  · exact fun ε he => (balanced ε he).mono (fun D h => (h _ (hA D)).2)

end Observation.Short
