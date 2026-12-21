module

public import Mathlib.Algebra.GCDMonoid.Nat
public import Observation.Family
public import Observation.Chebyshev
public import Mathlib.Algebra.GCDMonoid.Finset

@[expose] public section


/-!
# The lower bound on the largest queried index

Constant-branch coverage gives the lcm of all indices up to 2D as a divisor
of a single path product. We give both the prime-log consequence from the
manuscript and an elementary exponential bound, independent of the PNT.
-/
noncomputable section
namespace Observation.Horizon
open Observation.Family Observation.Queries Observation.Prefix Observation.Chebyshev
open scoped BigOperators

abbrev Tree (D q : ℕ) := Policy ℕ (Fin (2*D+1)) q
variable {D q : ℕ}

/-- The first letter on the base word is zero in the encoding of Family.
Zero queries also have the same answer on every candidate, though that answer
need not be zero. The following deterministic version therefore normalizes
those branches explicitly. -/
def flatReply (D i : ℕ) : Fin (2*D+1) :=
  if i = 0 then ⟨D,by omega⟩ else 0

/-- Product over the actual branch on the flat word. Index zero contributes
one since it cannot separate any words. -/
def branchProduct : {q : ℕ} → Tree D q → ℕ
  | _, .stop _ => 1
  | _, .ask i next => max i 1 * branchProduct (next (flatReply D i))

/-- Only the query indices on the constant-word branch are bounded here. -/
def OnFlat (H : ℕ) : {q : ℕ} → Tree D q → Prop
  | _, .stop _ => True
  | _, .ask i next => i ≤ H ∧ OnFlat H (next (flatReply D i))

theorem product_pos (p : Tree D q) : 0 < branchProduct p := by
  induction p with
  | stop => exact Nat.one_pos
  | ask i next ih =>
    rw [branchProduct]
    exact Nat.mul_pos (by omega) (ih (flatReply D i))

theorem product_le (p : Tree D q) (H : ℕ) (hH : 0 < H) (h : OnFlat H p) :
    branchProduct p ≤ H^q := by
  induction p with
  | stop => exact Nat.one_le_pow _ _ hH
  | ask i next ih =>
    rw [OnFlat] at h
    rw [branchProduct, pow_succ']
    exact Nat.mul_le_mul (max_le h.1 hH) (ih (flatReply D i) h.2)


def flat (D : ℕ) : Words D false := by
  let b := spike 1 (-(D:ℤ))
  refine ⟨word id b,b,?_,rfl⟩
  change Signed id D b
  intro n hn
  simp [b,word_spike _ _ _ _ hn]

theorem flat_correct (D i : ℕ) : letter (flat D) i = flatReply D i := by
  apply Fin.ext
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · simp [letter,flatReply,flat,word]
  · simp [letter,flatReply,hi.ne',flat,word_spike _ _ _ _ hi]

def Recovers (p : Tree D q) : Prop :=
  Function.Injective (fun x : Words D false => transcript letter 0 x p)

theorem indistinguishable (p : Tree D q) (y : Words D false) (d : ℕ)
    (hn : ¬ d ∣ branchProduct p)
    (hxy : ∀ i, 0 < i → ((flat D).val i ≠ y.val i ↔ d ∣ i)) :
    transcript letter 0 (flat D) p = transcript letter 0 y p := by
  induction p with
  | stop => rfl
  | ask i next ih =>
    rw [branchProduct] at hn
    have he : letter y i = flatReply D i := by
      rw [←flat_correct,letter_eq]
      rcases Nat.eq_zero_or_pos i with rfl|hi
      · rw [eq_word y,eq_word (flat D)]
        simp [word]
      · by_contra hne
        apply hn
        have hd := (hxy i hi).mp (Ne.symm hne)
        exact dvd_mul_of_dvd_left (by rwa [max_eq_left hi]) _
    rw [transcript,transcript,flat_correct,he]
    rw [ih (flatReply D i) (fun hd => hn (dvd_mul_of_dvd_right hd _))]

/-- Every positive d ≤ 2D divides the product on the same branch. -/
theorem branch_covers (p : Tree D q) (hr : Recovers p) (d : ℕ)
    (hd : 0 < d) (hle : d ≤ 2*D) : d ∣ branchProduct p := by
  obtain ⟨_,hy,hxy⟩ := signed_witness id rfl D d hd hle
  let b := spike 1 (-(D:ℤ)) + spike d 1
  let y : Words D false := ⟨word id b,b,hy,rfl⟩
  by_contra hn
  have h := hr (indistinguishable p y d hn hxy)
  exact ((hxy d hd).mpr dvd_rfl) (congrArg (fun w : Words D false => w.val d) h)

theorem full_lcm (p : Tree D q) (hr : Recovers p) :
    (Finset.Icc 1 (2*D)).lcm id ∣ branchProduct p := by
  apply Finset.lcm_dvd
  intro d hd
  exact branch_covers p hr d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2

theorem prime_product (p : Tree D q) (hr : Recovers p) :
    (∏ a ∈ primesLE (2*D), a) ∣ branchProduct p := by
  apply dvd_trans _ (Nat.prod_primeFactors_dvd _)
  apply Finset.prod_dvd_prod_of_subset _ _ id
  intro a ha
  obtain ⟨hpr,hle⟩ := mem_primesLE.mp ha
  exact Nat.mem_primeFactors.mpr ⟨hpr, branch_covers p hr _ hpr.pos hle, (product_pos p).ne'⟩

theorem horizon_lower (p : Tree D q) (hr : Recovers p)
    (H : ℕ) (hH : 0 < H) (hf : OnFlat H p) :
    (∑ a ∈ primesLE (2*D), Real.log (a:ℝ)) ≤ (q:ℝ) * Real.log (H:ℝ) := by
  have pos (a : ℕ) (ha : a ∈ primesLE (2*D)) : 0 < (a:ℝ) := by
    exact_mod_cast (mem_primesLE.mp ha).1.pos
  have hb := (Nat.le_of_dvd (product_pos p) (prime_product p hr)).trans (product_le p H hH hf)
  rw [← Real.log_prod (fun a ha => (pos a ha).ne'), ← Real.log_pow]
  apply Real.log_le_log (Finset.prod_pos pos)
  rw [← Nat.cast_prod]
  exact_mod_cast hb

/-- A central binomial coefficient divides the branch product, by the
elementary bound on the prime powers in its factorization. -/
theorem central_dvd (p : Tree D q) (hr : Recovers p) (hD : 0 < D) :
    D.centralBinom ∣ branchProduct p := by
  apply (Nat.factorization_prime_le_iff_dvd (Nat.centralBinom_pos D).ne'
    (product_pos p).ne').mp
  intro a ha
  apply (ha.pow_dvd_iff_le_factorization (product_pos p).ne').mp
  apply branch_covers p hr _ (pow_pos ha.pos _)
  exact Nat.pow_factorization_choose_le (k:=D) (p:=a) (n:=2*D) (by omega)

theorem exponential (p : Tree D q) (hr : Recovers p) (hD : 0 < D)
    (H : ℕ) (hH : 0 < H) (hf : OnFlat H p) : (2:ℕ)^D ≤ H^q := by
  exact (central_lower D hD).trans ((Nat.le_of_dvd (product_pos p)
    (central_dvd p hr hD)).trans (product_le p H hH hf))

theorem log_lower (p : Tree D q) (hr : Recovers p) (hD : 0 < D)
    (H : ℕ) (hH : 0 < H) (hf : OnFlat H p) :
    (D:ℝ)*Real.log 2 ≤ (q:ℝ)*Real.log (H:ℝ) := by
  rw [← Real.log_pow, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast exponential p hr hD H hH hf)

end Observation.Horizon
