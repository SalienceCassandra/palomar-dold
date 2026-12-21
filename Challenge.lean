module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.NumberTheory.Divisors

/-!
# Exact sampling of bounded signed Dold sequences

A reading at a positive integer returns the exact integer sequence value.
The bound D is known. A fixed set of positions must distinguish every
pair at that bound, regardless of cancellation among divisor contributions.

The two limits use natural logarithms. The second measures the growth of
the logarithm of the largest position, which is proportional to the number
of digits needed to write it. These theorems concern observations only.
-/

@[expose] public section
noncomputable section
namespace DoldSampling

open Filter
open scoped Topology

/-- The integer coefficient at each positive divisor d contributes d times
its value. At index zero Lean's divisor set is empty, so every sum is zero. -/
def divisorSum (b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (d : ℤ) * b d

/-- The coefficients are signed integers, fixed across all readings.
The bound D applies to the absolute value of the sum at every positive index.
There is no support or period restriction on the input. -/
abbrev Sequence (D : ℕ) :=
  { w : ℕ → ℤ // ∃ b, (∀ n, 0 < n → |divisorSum b n| ≤ (D : ℤ)) ∧ w = divisorSum b }

/-- Every position is positive and agreement there implies sequence equality. -/
def Identifies (D : ℕ) (A : Finset ℕ) : Prop :=
  (∀ n ∈ A, 0 < n) ∧
    ∀ x y : Sequence D, (∀ n ∈ A, x.val n = y.val n) → x = y

/-- One family of fixed designs attains both exponents as D tends to infinity.
The number of readings grows as D to the power 2/3 up to a subpower factor. The
logarithm of the largest index grows with exponent 1/3 on those same designs.
The convention for the maximum of an empty set is zero. -/
theorem simultaneous :
    ∃ A : ℕ → Finset ℕ, (∀ D, Identifies D (A D)) ∧
      Tendsto (fun D => Real.log (A D).card / Real.log D) atTop (𝓝 (2/3 : ℝ)) ∧
      Tendsto (fun D => Real.log (Real.log ((A D).sup id : ℕ)) / Real.log D)
        atTop (𝓝 (1/3 : ℝ)) := by
  sorry

/-- A deterministic policy with at most q queries can stop immediately,
or query any positive n and select its next policy from the integer answer.
Repetition is allowed and the budget drops by one at each query. -/
inductive Plan : ℕ → Type where
  | stop (q : ℕ) : Plan q
  | ask {q : ℕ} (n : ℕ) (positive : 0 < n) (next : ℤ → Plan q) : Plan (q+1)

/-- List the integer replies up to the stopping point. -/
def answers (w : ℕ → ℤ) : {q : ℕ} → Plan q → List ℤ
  | _, .stop _ => []
  | _, .ask n _ next => w n :: answers w (next (w n))

/-- An adaptive procedure is exact if the replies determine the entire sequence. -/
def Recovers (D : ℕ) {q : ℕ} (p : Plan q) : Prop :=
  Function.Injective (fun x : Sequence D => answers x.val p)

/-- Every query on the single branch that always receives the answer −D
has index at most H. That branch occurs for the constant sequence −D on
positive indices, realized by b(1) = −D with all other coefficients zero. -/
def OnConstant (D H : ℕ) : {q : ℕ} → Plan q → Prop
  | _, .stop _ => True
  | _, .ask n _ next => n ≤ H ∧ OnConstant D H (next (-(D : ℤ)))

/-- For every positive slack and all sufficiently large D, every exact
deterministic adaptive procedure needs a query budget of at least
D raised to the power (2/3 − ε). -/
theorem adaptive_count (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ {q : ℕ} (p : Plan q), Recovers D p →
      (D : ℝ) ^ (2/3 - ε) ≤ (q : ℝ) := by
  sorry

/-- At near-optimal count, the logarithmic horizon exponent 1/3 is
necessary even on the constant input. The count slack is half of ε. -/
theorem adaptive_horizon (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ {q : ℕ} (p : Plan q), Recovers D p →
      (q : ℝ) ≤ (D : ℝ) ^ (2/3 + ε/2) →
      ∀ H : ℕ, 0 < H → OnConstant D H p → (D : ℝ) ^ (1/3 - ε) ≤ Real.log H := by
  sorry

end DoldSampling
