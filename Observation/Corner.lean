module

public import Observation.Law
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section


/-! A uniform probability bound for every maximal index on an arbitrary
divisor grid. This is the finite form of the corner lemma. -/

namespace Observation.Corner

open Finset Observation.Law
noncomputable section

/-- A coefficient array with a specified divisibility-maximal active index. -/
def Active (L : ℕ) (c : ℕ → ℝ) (d : ℕ) : Prop :=
  d ∣ L ∧ c d ≠ 0 ∧ ∀ b, b ∣ L → d ∣ b → b ≠ d → c b = 0

def reading (c : ℕ → ℝ) (v : ℕ) : ℝ := ∑ b ∈ v.divisors, c b

open scoped Classical in
def hit (z : ℝ) : ℝ := if z ≠ 0 then 1 else 0

theorem hit_nonneg (z : ℝ) : 0 ≤ hit z := by
  unfold hit
  split <;> simp

def Detect (L : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ (c : ℕ → ℝ) (d : ℕ), Active L c d →
    1 / (d.divisors.card : ℝ)^3 ≤ ∑ v ∈ L.divisors, w v * hit (reading c v)

/-- A divisor sum on a coprime product is a sum over its rectangular grid. -/
theorem grid {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) (f : ℕ → ℝ) :
    (∑ d ∈ (m*n).divisors, f d) =
        ∑ x ∈ m.divisors, ∑ y ∈ n.divisors, f (x*y) := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun t => t.1*t.2) (fun d => (d.gcd m, d.gcd n)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hx).1
      (Nat.mem_divisors.mp hy).1, mul_ne_zero hm hn⟩
  · intro d _
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hm⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hn⟩⟩
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have hu := (Nat.mem_divisors.mp hx).1
    have hv := (Nat.mem_divisors.mp hy).1
    exact Prod.ext (by simpa [Nat.mul_comm y x] using
      Nat.gcd_mul_of_coprime_of_dvd (h.symm.of_dvd_left hv) hu)
      (Nat.gcd_mul_of_coprime_of_dvd (h.of_dvd_left hu) hv)
  · exact fun _ hd => (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime h).mpr
      (Nat.mem_divisors.mp hd).1
  · exact fun _ _ => rfl

def mass (n i : ℕ) : ℝ := tail n i - tail n (i+1)

theorem mass_nonneg (n i : ℕ) : 0 ≤ mass n i := sub_nonneg.mpr (tail_monotone_step _ _)

theorem mass_total (n : ℕ) : ∑ i ∈ range (n+1), mass n i = 1 := by
  simpa [mass] using tail_sum n 0 (Nat.zero_le n)

theorem mass_bound {n i : ℕ} (hi : i ≤ n) :
    1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) ≤ mass n i := by
  have hineq : tail n (i+1) ≤ 1 / ((i : ℝ) + 2) := by
    unfold tail
    split
    · rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    · positivity
  unfold mass
  rw [show tail n i = 1 / ((i : ℝ) + 1) by exact ite_eq_left hi]
  refine le_trans (le_of_eq ?_) (sub_le_sub_left hineq _)
  field_simp
  ring

def joint (p n m : ℕ) (w : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), if i = Nat.factorization t p then mass n i * w (t.gcd m) else 0

theorem joint_grid {p n m : ℕ} (hp : p.Prime) (h : p.Coprime m)
    (w : ℕ → ℝ) {i v : ℕ} (hi : i ≤ n) (hv : v ∣ m) :
    joint p n m w (p^i*v) = mass n i * w v := by
  have hv0 : v ≠ 0 := by
    intro he
    have h0 : p ∣ m := (dvd_zero p).trans (he ▸ hv)
    exact hp.coprime_iff_not_dvd.mp h h0
  have hnv : ¬ p ∣ v := hp.coprime_iff_not_dvd.mp (h.of_dvd_right hv)
  have hfactor : (p^i*v).factorization p = i := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hv0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnv, add_zero, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
  unfold joint
  rw [hfactor, sum_ite_eq', ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hi)),
    Nat.gcd_mul_of_coprime_of_dvd (h.pow_left i) hv]

theorem joint_expect {p n m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (h : p.Coprime m)
    (w f : ℕ → ℝ) :
    (∑ v ∈ (p^n*m).divisors, joint p n m w v * f v) =
      ∑ i ∈ range (n+1), ∑ v ∈ m.divisors, mass n i * w v * f (p^i*v) := by
  rw [grid (pow_ne_zero _ hp.ne_zero) hm (h.pow_left n), Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi => sum_congr rfl fun v hv => ?_
  rw [joint_grid hp h w (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.mem_divisors.mp hv).1]

private theorem factor {p n m d : ℕ} (hp : p.Prime) (h : p.Coprime m) (hd : d ∣ p^n*m) :
    ∃ e b : ℕ, e ≤ n ∧ b ∣ m ∧ d = p^e*b := by
  obtain ⟨e,he,hf⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right d (p^n))
  refine ⟨e,d.gcd m,he,Nat.gcd_dvd_right _ _,?_⟩
  rw [← hf]
  exact ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (h.pow_left n)).mpr hd).symm

theorem joint_tail {p n m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (h : p.Coprime m)
    {w : ℕ → ℝ} (hw : Tails m w) : Tails (p^n*m) (joint p n m w) := by
  refine ⟨fun t => sum_nonneg fun i _ => ite_nonneg (mul_nonneg (mass_nonneg _ _) (hw.1 _)) le_rfl, ?_⟩
  intro d hd
  obtain ⟨e,b,he,hb,rfl⟩ := factor hp h hd
  have hc := (h.of_dvd_right hb).pow_left e
  rw [grid (pow_ne_zero _ hp.ne_zero) hm (h.pow_left n), Nat.sum_divisors_prime_pow hp,
    hc.card_divisors_mul, Nat.divisors_prime_pow hp, card_map, card_range, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, ← one_div_mul_one_div, ← tail_sum n e he, ← hw.2 b hb, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hv' := (Nat.mem_divisors.mp hv).1
  have hdv := split_dvd (h.pow_left n) (pow_dvd_pow p he) hb (pow_dvd_pow p hi') hv'
  rw [joint_grid hp h w hi' hv']
  by_cases h1 : e ≤ i <;> by_cases h2 : b ∣ v <;>
    simp [hdv, Nat.pow_dvd_pow_iff_le_right hp.one_lt, h1, h2, mass]

def chunk (c : ℕ → ℝ) (p i b : ℕ) : ℝ :=
  ∑ j ∈ range (i+1), c (p^j*b)

/-- Freeze the exponent of a single prime. -/
theorem freeze {p v : ℕ} (hp : p.Prime) (hv : v ≠ 0) (h : p.Coprime v)
    (c : ℕ → ℝ) (i : ℕ) :
    reading c (p^i*v) = reading (chunk c p i) v := by
  unfold reading chunk
  rw [grid (pow_ne_zero _ hp.ne_zero) hv (h.pow_left i), Nat.sum_divisors_prime_pow hp,
    sum_comm]

/-- The jump along that prime retains precisely the terms of one exponent. -/
theorem jump {p v : ℕ} (hp : p.Prime) (hv : v ≠ 0) (h : p.Coprime v)
    (c : ℕ → ℝ) (i : ℕ) :
    reading c (p^(i+1)*v) = reading c (p^i*v) + reading (fun u => c (p^(i+1)*u)) v := by
  rw [freeze hp hv h, freeze hp hv h]
  simp only [reading, chunk, sum_range_succ (fun j => c (p^j*_)) (i+1), sum_add_distrib]

private theorem active_zero {p n m b : ℕ} (hp : p.Prime) (h : p.Coprime m)
    (hb : b ∣ m) {c : ℕ → ℝ} (ha : Active (p^n*m) c b) {i : ℕ} (hi : i ≤ n) :
    Active m (chunk c p i) b := by
  refine ⟨hb, ?_, ?_⟩
  · unfold chunk
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos i))]
    · simpa using ha.2.1
    intro j hj hj0
    have hjn : j ≤ n := le_trans (Nat.le_of_lt_succ (mem_range.mp hj)) hi
    refine ha.2.2 _ (Nat.mul_dvd_mul (pow_dvd_pow p hjn) hb) (dvd_mul_left _ _) ?_
    intro he
    have hpj : p ∣ p^j := by
      simpa only [pow_one] using pow_dvd_pow p (Nat.one_le_iff_ne_zero.mpr hj0)
    exact (hp.coprime_iff_not_dvd.mp h) ((hpj.trans (dvd_mul_right _ _)).trans (he.symm ▸ hb))
  · intro u hu hbu hne
    refine sum_eq_zero ?_
    intro j hj
    have hjn : j ≤ n := le_trans (Nat.le_of_lt_succ (mem_range.mp hj)) hi
    refine ha.2.2 _ (Nat.mul_dvd_mul (pow_dvd_pow p hjn) hu) (hbu.trans (dvd_mul_left _ _)) ?_
    intro he
    exact hne (Nat.dvd_antisymm (he ▸ dvd_mul_left u (p^j)) hbu)

private theorem active_slice {p n m e b : ℕ} (hp : p.Prime) (he : e ≤ n) (hb : b ∣ m)
    {c : ℕ → ℝ} (ha : Active (p^n*m) c (p^e*b)) :
    Active m (fun u => c (p^e*u)) b := by
  refine ⟨hb,ha.2.1,?_⟩
  intro u hu hbu hne
  exact ha.2.2 _ (Nat.mul_dvd_mul (pow_dvd_pow _ he) hu)
    (Nat.mul_dvd_mul (dvd_refl _) hbu) (fun heq => hne (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) heq))

theorem two_masses {n i : ℕ} (hi : i+1 ≤ n) :
    1 / (((i+1 : ℕ) : ℝ)+1)^3 ≤ mass n i ∧
    1 / (((i+1 : ℕ) : ℝ)+1)^3 ≤ mass n (i+1) := by
  rw [Nat.cast_add, Nat.cast_one]
  have h3 : 0 ≤ (i : ℝ)^3 := by positivity
  have h2 : 0 ≤ (i : ℝ)^2 := by positivity
  have h1 : 0 ≤ (i : ℝ) := by positivity
  constructor
  · refine (one_div_le_one_div_of_le (by positivity) ?_).trans (mass_bound (by omega : i ≤ n))
    nlinarith
  · refine (one_div_le_one_div_of_le (by positivity) ?_).trans (mass_bound hi)
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem hit_jump {i n : ℕ} (hi : i+1 ≤ n) (f : ℕ → ℝ) (z : ℝ) (he : f (i+1) = f i + z) :
    (1 / (((i+1 : ℕ) : ℝ)+1)^3) * hit z ≤
      ∑ j ∈ range (n+1), mass n j * hit (f j) := by
  have h0 (j : ℕ) (_ : j ∈ range (n+1)) : 0 ≤ mass n j * hit (f j) :=
    mul_nonneg (mass_nonneg _ _) (hit_nonneg _)
  by_cases hz : z = 0
  · simpa [hit, hz] using sum_nonneg h0
  · by_cases hf : f i = 0
    · have hn : f (i+1) ≠ 0 := by simpa [he,hf] using hz
      refine le_trans ?_ (single_le_sum h0 (mem_range.mpr (Nat.lt_succ_of_le hi)))
      simpa [hit, hz, hn] using (two_masses hi).2
    · refine le_trans ?_ (single_le_sum h0 (mem_range.mpr (show i < n+1 by omega)))
      simpa [hit, hz, hf] using (two_masses hi).1

theorem joint_detect {p n m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (h : p.Coprime m)
    {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t) (ih : Detect m w) :
    Detect (p^n*m) (joint p n m w) := by
  intro c d hd
  obtain ⟨e,b,he,hb,rfl⟩ := factor hp h hd.1
  rw [joint_expect hp hm h w (fun v => hit (reading c v))]
  have hv0 : ∀ v ∈ m.divisors, v ≠ 0 := fun _ hv => (Nat.pos_of_mem_divisors hv).ne'
  have hcv : ∀ v ∈ m.divisors, p.Coprime v :=
    fun _ hv => h.of_dvd_right (Nat.mem_divisors.mp hv).1
  cases e with
  | zero =>
    simp only [pow_zero, one_mul] at hd ⊢
    calc
      _ = ∑ i ∈ range (n+1), mass n i * (1 / (b.divisors.card : ℝ)^3) := by
        rw [← sum_mul, mass_total, one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        have hk := active_zero hp h hb hd (Nat.le_of_lt_succ (mem_range.mp hi))
        refine (mul_le_mul_of_nonneg_left (ih _ b hk) (mass_nonneg n i)).trans_eq ?_
        rw [mul_sum]
        refine sum_congr rfl fun v hv => ?_
        rw [freeze hp (hv0 v hv) (hcv v hv) c i, mul_assoc]
  | succ i =>
    have hc := (h.of_dvd_right hb).pow_left (i+1)
    rw [hc.card_divisors_mul, Nat.divisors_prime_pow hp, card_map, card_range,
      Nat.cast_mul, mul_pow, ← one_div_mul_one_div, Nat.cast_add _ 1, Nat.cast_one, sum_comm]
    have hk := active_slice hp he hb hd
    refine (mul_le_mul_of_nonneg_left (ih _ b hk) (by positivity)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    have hj := hit_jump he (fun j => reading c (p^j*v)) _
      (jump hp (hv0 v hv) (hcv v hv) c i)
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hj (hw v)).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

private theorem detect_aux (L : ℕ) : L ≠ 0 → ∃ w, Tails L w ∧ Detect L w := by
  refine Nat.recOnPrimePow (motive := fun L => L ≠ 0 → ∃ w, Tails L w ∧ Detect L w) ?_ ?_ ?_ L
  · exact fun h => False.elim (h rfl)
  · intro _
    refine ⟨fun _ => 1, ⟨fun _ => zero_le_one, ?_⟩, ?_⟩
    · intro d hd
      obtain rfl := Nat.eq_one_of_dvd_one hd
      simp
    · intro c d hd
      obtain rfl := Nat.eq_one_of_dvd_one hd.1
      simp [hit, reading, hd.2.1]
  · intro m p n hp hn _ ih hL
    have hm := (mul_ne_zero_iff.mp hL).2
    have h := hp.coprime_iff_not_dvd.mpr hn
    obtain ⟨w,hw,hi⟩ := ih hm
    exact ⟨joint p n m w, joint_tail hp hm h hw, joint_detect hp hm h hw.1 hi⟩

/-- One probability law satisfies both the moment identities and the uniform
corner lower bound for every real array and every maximal active index. -/
theorem exists_detect (L : ℕ) (hL : L ≠ 0) :
    ∃ w : ℕ → ℝ, Tails L w ∧ (∑ v ∈ L.divisors, w v) = 1 ∧ Detect L w := by
  obtain ⟨w,hw,hi⟩ := detect_aux L hL
  exact ⟨w, hw, by simpa using hw.2 1 (one_dvd L), hi⟩

end
end Observation.Corner
