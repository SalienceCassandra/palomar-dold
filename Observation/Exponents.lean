module

public import Observation.Universe
public import Observation.Weighted
public import Observation.Eligibility

@[expose] public section


/-! # General observation exponents, in the epsilon formulation
Finite admissibility, entropy, nonadaptive designs and adaptive lower bounds
are derived for the actual class of infinite words. -/
namespace Observation.Universe
open Prefix Finset Filter
noncomputable section

theorem support_size (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i)
    (α : ℝ) (hα : 0 < α)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (d:ℝ)^(α-ε) ≤ (a d : ℝ))
    (T : ℕ → ℕ) (ht : ∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop, (T D : ℝ) ≤ (D:ℝ)^η)
    (pos : Bool) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ R, Cover a D R (T D) → 0 < T D →
    ∀ x : Words a D pos, ((active R (coeff x)).card:ℝ) ≤ (D:ℝ)^(rate α pos + ε) := by
  cases pos
  · obtain ⟨η,hη,hη',hc⟩ := WeightedGrowth.signed_support T ht α hα ε he
    obtain ⟨C,hC,hE⟩ := Weighted.signed_energy a α ha hl η ⟨hη,hη'⟩
    filter_upwards [hc C hC] with D hd
    intro R hR _ x
    let S := active R (coeff x)
    refine hd (Sparse.tops S).card S.card (hE D _ (signed x) S (mem_active hR x)) ?_
    apply Sparse.card_by_tops S (fun i hi => ((mem_active hR x i).mp hi).1)
    intro i hi
    obtain ⟨hp,hne⟩ := (mem_active hR x i).mp hi
    exact (hR i hp (active_bound a D _ (signed x) i hp hne)).2.1
  · obtain ⟨η,hη,hη',hc⟩ := WeightedGrowth.positive_support T ht α hα ε he
    obtain ⟨C,hC,hE⟩ := Weighted.positive_energy a α ha hl η ⟨hη,hη'⟩
    filter_upwards [hc C hC] with D hd
    intro R hR hT x
    let S := active R (coeff x)
    exact hd S.card S.card (hE D _ (admissible x) S (mem_active hR x))
      (Nat.le_mul_of_pos_right _ hT)

theorem all_upper (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i)
    (α : ℝ) (hα : 0 < α)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (d:ℝ)^(α-ε) ≤ (a d : ℝ))
    (pos : Bool) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, Finite (Words a D pos) ∧ entropy a D pos ≤ (D:ℝ)^(rate α pos + ε) ∧
      ∃ q : ℕ, (q:ℝ) ≤ (D:ℝ)^(rate α pos + ε) ∧ Fixed a D pos q := by
  obtain ⟨r,T,ht,hcover⟩ := Eligibility.cover a α hα hl
  have hβ : 0 < rate α pos := by cases pos <;> simp [rate] <;> positivity
  filter_upwards [hcover, support_size a ha α hα hl T ht pos (ε/2) (by positivity),
    WeightedGrowth.upper r T ht (rate α pos) hβ ε he] with D hc hs hu
  letI := finite ha (show Cover a D (D^r) (T D) from hc.2) pos
  letI := Fintype.ofFinite (Words a D pos)
  refine ⟨inferInstance,?_⟩
  let size := fun x : Words a D pos => (active (D^r) (coeff x)).card
  obtain ⟨x,_,hx⟩ := exists_mem_eq_sup univ univ_nonempty size
  refine upper_step ha (show Cover a D (D^r) (T D) from hc.2) hc.1
    (univ.sup size) (fun y => le_sup (f:=size) (mem_univ y)) _ (hu _ ?_)
  rw [hx]
  exact hs _ hc.2 hc.1 x

theorem all_lower (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i)
    (α : ℝ) (hα : 0 < α)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (a d:ℝ) ≤ (d:ℝ)^(α+ε))
    (pos : Bool) (β : ℝ) (hβ : β < rate α pos) :
    ∀ᶠ D : ℕ in atTop, Finite (Words a D pos) → (D:ℝ)^β ≤ entropy a D pos := by
  cases pos
  · filter_upwards [eventually_ge_atTop 1, Signs.weighted_entropy_lower a ha α hα hw β hβ]
      with D hd h
    intro hf
    exact entropy_ge hd h
  · filter_upwards [eventually_ge_atTop 1, WeightGrowth.entropy_lower a ha α hα hw β hβ]
      with D hd h
    intro hf
    exact entropy_ge hd h

/-- The two-sided asymptotic formulation of Theorem 5.1.
The assumption a(1)=1 is needed for the exact signed prefix witnesses, not here. -/
theorem observation_exponents (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i)
    (α : ℝ) (hα : 0 < α)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (d:ℝ)^(α-ε) ≤ (a d:ℝ))
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (a d:ℝ) ≤ (d:ℝ)^(α+ε))
    (pos : Bool) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, Finite (Words a D pos) ∧
      ((D:ℝ)^(rate α pos-ε) ≤ entropy a D pos ∧ entropy a D pos ≤ (D:ℝ)^(rate α pos+ε)) ∧
      (∃ q : ℕ, (q:ℝ) ≤ (D:ℝ)^(rate α pos+ε) ∧ Fixed a D pos q ∧ Adaptive a D pos q) ∧
      (∀ q : ℕ, Fixed a D pos q ∨ Adaptive a D pos q → (D:ℝ)^(rate α pos-ε) ≤ (q:ℝ)) := by
  filter_upwards [eventually_ge_atTop 1, all_upper a ha α hα hl pos ε he,
    all_lower a ha α hα hw pos (rate α pos-ε) (by linarith),
    all_lower a ha α hα hw pos (rate α pos-ε/2) (by linarith),
    Growth.divide_log (rate α pos-ε/2) (rate α pos-ε) (by linarith)] with D hd hu h₁ h₂ hg
  obtain ⟨hf,he',q,hq,hf'⟩ := hu
  refine ⟨hf,⟨h₁ hf,he'⟩,⟨q,hq,hf',fixed_adaptive hf'⟩,fun n hn => ?_⟩
  exact (hg _ (h₂ hf)).trans (adaptive_cost hd (hn.elim fixed_adaptive id))

end
end Observation.Universe
