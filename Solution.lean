module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.NumberTheory.Divisors
public import Observation.ShortSharp

/-!
# Proofs of the three Dold sampling theorems

The fixed result uses the joint minimizer in Observation.Short. The two
adaptive lower bounds transfer to positive-index trees with raw integer
answers via the encoding proved below.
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
  obtain ⟨A, ha, hc, hh⟩ := Observation.Short.simultaneous
  exact ⟨A, fun D => (ha D).1, hc, hh⟩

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

/- The proof library branches on finite indices for the integers in [−D, D]
and pads early stops. Translate each arbitrary integer-response plan into
that model. Equality of padded paths implies equality of actual answer lists. -/
open Observation

private def decode {D : ℕ} (a : Fin (2*D+1)) : ℤ := (a.val : ℤ) - D

private theorem decode_letter {D : ℕ} (x : Family.Words D false) (n : ℕ) :
    decode (Family.letter x n) = x.val n := by
  have hx := abs_le.mp (Family.value_bound x n)
  simp only [decode, Family.letter]
  omega

private def encode (D : ℕ) : {q : ℕ} → Plan q → Horizon.Tree D q
  | _, .stop q => .stop q
  | _, .ask n _ next => .ask n (fun a => encode D (next (decode a)))

private theorem faithful {D q : ℕ} (x y : Family.Words D false) (p : Plan q)
    (h : Queries.transcript Family.letter 0 x (encode D p) =
      Queries.transcript Family.letter 0 y (encode D p)) :
    answers x.val p = answers y.val p := by
  induction p with
  | stop => rfl
  | ask n _ next ih =>
    simp only [encode, Queries.transcript] at h
    have he : Family.letter x n = Family.letter y n := by
      simpa only [Fin.cons_zero] using congrFun h 0
    rw [he] at h
    rw [answers, answers, (Family.letter_eq x y n).mp he]
    refine congrArg (List.cons _) (ih (y.val n) ?_)
    funext i
    simpa only [Fin.cons_succ, decode_letter] using congrFun h i.succ

private theorem recovers_encoded {D q : ℕ} {p : Plan q} (h : Recovers D p) :
    Horizon.Recovers (encode D p) := by
  intro x y he
  exact @h x y (faithful x y p he)

private theorem on_constant_encoded {D H q : ℕ} {p : Plan q} (h : OnConstant D H p) :
    Horizon.OnFlat H (encode D p) := by
  induction p with
  | stop => trivial
  | ask n hn next ih =>
    rw [OnConstant] at h
    simp only [encode, Horizon.OnFlat, Horizon.flatReply, ite_eq_right hn.ne']
    have hd : decode (D := D) 0 = -(D : ℤ) := by simp [decode]
    rw [hd]
    exact ⟨h.1, ih _ h.2⟩

/-- For every positive slack and all sufficiently large D, every exact
deterministic adaptive procedure needs a query budget of at least
D raised to the power (2/3 − ε). -/
theorem adaptive_count (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ {q : ℕ} (p : Plan q), Recovers D p →
      (D : ℝ) ^ (2/3 - ε) ≤ (q : ℝ) := by
  have lower := Family.lower_depth false (2/3 - ε) (by simp [Family.exponent, hε])
  filter_upwards [lower] with D h
  intro q p hp
  exact h q ⟨encode D p, recovers_encoded hp⟩

/-- At near-optimal count, the logarithmic horizon exponent 1/3 is
necessary even on the constant input. The count slack is half of ε. -/
theorem adaptive_horizon (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ {q : ℕ} (p : Plan q), Recovers D p →
      (q : ℝ) ≤ (D : ℝ) ^ (2/3 + ε/2) →
      ∀ H : ℕ, 0 < H → OnConstant D H p → (D : ℝ) ^ (1/3 - ε) ≤ Real.log H := by
  filter_upwards [Horizon.one_third ε hε] with D h
  intro q p hr hq H hH hc
  exact h (encode D p) (recovers_encoded hr) hq H hH (on_constant_encoded hc)

end DoldSampling
