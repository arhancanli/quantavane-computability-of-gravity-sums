import Mathlib
/-! Abstract part of "The mean volume in simplicial quantum gravity on an unrecognisable four-manifold is not a computable number".
Index i = number of a triangulation in a computable listing of all triangulations considered.
f = a computable listing without repetition of those that have the prescribed topology.
Undecidability of the topology is never proved here: it enters as the hypothesis of the last corollaries. -/
open Finset Filter Topology
namespace QGComp
variable {α : Type*} [Primcodable α]

/-- Computable sequence of reals: uniform rational approximations (a - b)/c to accuracy 2^-n. -/
def CompSeq (x : ℕ → ℝ) : Prop :=
  ∃ a b c : ℕ → ℕ → ℕ, Computable₂ a ∧ Computable₂ b ∧ Computable₂ c ∧
    ∀ i n, 0 < c i n ∧ |x i - ((a i n : ℝ) - b i n) / c i n| ≤ 1 / 2 ^ n
/-- Computable real number. -/
def CompReal (x : ℝ) : Prop := CompSeq fun _ => x

theorem cadd {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x + g x :=
  (Primrec.to_comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)).comp (hf.pair hg)
theorem csub {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x - g x :=
  (Primrec.to_comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)).comp (hf.pair hg)
theorem cmul {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x * g x :=
  (Primrec.to_comp (Primrec.nat_mul.comp Primrec.fst Primrec.snd)).comp (hf.pair hg)
theorem cdiv {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x / g x :=
  (Primrec.to_comp (Primrec.nat_div.comp Primrec.fst Primrec.snd)).comp (hf.pair hg)
theorem clt {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun x => decide (f x < g x) :=
  (Primrec.to_comp ((PrimrecRel.decide Primrec.nat_lt).comp Primrec.fst Primrec.snd)).comp (hf.pair hg)
theorem ceq {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun x => decide (f x = g x) :=
  (clt (csub (cadd (csub hf hg) (csub hg hf)) (Computable.const 0)) (Computable.const 1)).of_eq
    fun x => decide_eq_decide.2 (by omega)
theorem cor {f g : α → Bool} (hf : Computable f) (hg : Computable g) : Computable fun x => (f x || g x) :=
  (Primrec.to_comp ((Primrec.dom_bool₂ fun a b => (a || b)).comp Primrec.fst Primrec.snd)).comp (hf.pair hg)
theorem cand {f g : α → Bool} (hf : Computable f) (hg : Computable g) : Computable fun x => (f x && g x) :=
  (Primrec.to_comp ((Primrec.dom_bool₂ fun a b => (a && b)).comp Primrec.fst Primrec.snd)).comp (hf.pair hg)
theorem primrec_two_pow : Primrec fun n : ℕ => 2 ^ n := by
  have h2 : Primrec₂ fun (_ : ℕ) (m : ℕ) => 2 * m := Primrec.nat_double.comp Primrec.snd
  refine (Primrec.nat_rec₁ 1 h2).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun m => 2 * m) ih).trans (by show 2 * 2 ^ n = 2 ^ (n + 1); ring)
theorem cpow {f : α → ℕ} (hf : Computable f) : Computable fun x => 2 ^ f x :=
  (Primrec.to_comp primrec_two_pow).comp hf
theorem csum {h : α → ℕ → ℕ} (hh : Computable₂ h) {s : α → ℕ} (hs : Computable s) :
    Computable fun x => ∑ k ∈ range (s x), h x k := by
  have h1 : Computable₂ fun (x : α) (p : ℕ × ℕ) => p.2 + h x p.1 :=
    cadd (Computable.snd.comp Computable.snd)
      (hh.comp Computable.fst (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec hs (Computable.const 0) h1).of_eq fun x => ?_
  generalize s x = m
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ]; exact congrArg (· + h x m) ih

/-- Unbounded search that always succeeds is computable. -/
theorem search {test : ℕ → ℕ → Bool} (ht : Computable₂ test) (wit : ∀ i, ∃ j, test i j = true) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ i, test i (g i) = true := by
  classical
  refine ⟨fun i => Nat.find (wit i), ?_, fun i => Nat.find_spec (wit i)⟩
  have h1 : Partrec fun i => Nat.rfind fun j => (Part.some (test i j) : Part Bool) :=
    Partrec.rfind ht.partrec₂
  refine h1.of_eq fun i => ?_
  show Nat.rfind _ = Part.some (Nat.find (wit i))
  refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, fun {m} hm => ?_⟩)
  · exact Part.mem_some_iff.2 (Nat.find_spec (wit i)).symm
  · exact Part.mem_some_iff.2 (Bool.eq_false_iff.2 (Nat.find_min (wit i) hm)).symm

theorem fl (u c : ℕ) (hc : 0 < c) :
    ((u / c : ℕ) : ℝ) ≤ (u : ℝ) / c ∧ (u : ℝ) / c ≤ ((u / c : ℕ) : ℝ) + 1 := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  constructor
  · rw [le_div_iff₀ hc']; exact_mod_cast Nat.div_mul_le_self u c
  · rw [div_le_iff₀ hc', add_mul, one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a := u) hc).le

/-- Common denominators: integer approximations of x_i 2^n with error at most 2. -/
theorem CompSeq.dyadic {x : ℕ → ℝ} (hx : CompSeq x) : ∃ a b : ℕ → ℕ → ℕ,
    Computable₂ a ∧ Computable₂ b ∧ ∀ i n, |x i * 2 ^ n - ((a i n : ℝ) - b i n)| ≤ 2 := by
  obtain ⟨a, b, c, ha, hb, hc, h⟩ := hx
  refine ⟨fun i n => 2 ^ n * a i n / c i n, fun i n => 2 ^ n * b i n / c i n,
    cdiv (cmul (cpow Computable.snd) ha) hc, cdiv (cmul (cpow Computable.snd) hb) hc, fun i n => ?_⟩
  obtain ⟨h0, h1⟩ := h i n
  have hP : (0 : ℝ) < 2 ^ n := by positivity
  have e1 : |x i * 2 ^ n - ((2 ^ n * (a i n : ℝ)) / c i n - (2 ^ n * (b i n : ℝ)) / c i n)| ≤ 1 := by
    have : x i * 2 ^ n - ((2 ^ n * (a i n : ℝ)) / c i n - (2 ^ n * (b i n : ℝ)) / c i n)
        = (x i - ((a i n : ℝ) - b i n) / c i n) * 2 ^ n := by ring
    rw [this, abs_mul, abs_of_pos hP]
    calc _ ≤ 1 / 2 ^ n * 2 ^ n := mul_le_mul_of_nonneg_right h1 hP.le
      _ = 1 := by field_simp
  have f1 := fl (2 ^ n * a i n) (c i n) h0
  have f2 := fl (2 ^ n * b i n) (c i n) h0
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at f1 f2
  show |x i * 2 ^ n - (((2 ^ n * a i n / c i n : ℕ) : ℝ) - ((2 ^ n * b i n / c i n : ℕ) : ℝ))| ≤ 2
  rw [abs_le] at e1 ⊢
  constructor <;> linarith [e1.1, e1.2, f1.1, f1.2, f2.1, f2.2]

theorem CompSeq.sub {x y : ℕ → ℝ} (hx : CompSeq x) (hy : CompSeq y) : CompSeq fun i => x i - y i := by
  obtain ⟨a, b, c, ha, hb, hc, h⟩ := hx
  obtain ⟨a', b', c', ha', hb', hc', h'⟩ := hy
  have hn : Computable fun p : ℕ × ℕ => p.2 + 1 := cadd Computable.snd (Computable.const 1)
  have t : ∀ {g : ℕ → ℕ → ℕ}, Computable₂ g → Computable fun p : ℕ × ℕ => g p.1 (p.2 + 1) :=
    fun hg => hg.comp Computable.fst hn
  refine ⟨fun i n => a i (n+1) * c' i (n+1) + b' i (n+1) * c i (n+1),
    fun i n => b i (n+1) * c' i (n+1) + a' i (n+1) * c i (n+1), fun i n => c i (n+1) * c' i (n+1),
    cadd (cmul (t ha) (t hc')) (cmul (t hb') (t hc)), cadd (cmul (t hb) (t hc')) (cmul (t ha') (t hc)),
    cmul (t hc) (t hc'), fun i n => ?_⟩
  obtain ⟨h0, h1⟩ := h i (n+1)
  obtain ⟨h0', h1'⟩ := h' i (n+1)
  refine ⟨Nat.mul_pos h0 h0', ?_⟩
  have c0 : (c i (n+1) : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have c0' : (c' i (n+1) : ℝ) ≠ 0 := by exact_mod_cast h0'.ne'
  have e : x i - y i - (((a i (n+1) * c' i (n+1) + b' i (n+1) * c i (n+1) : ℕ) : ℝ)
      - ((b i (n+1) * c' i (n+1) + a' i (n+1) * c i (n+1) : ℕ) : ℝ)) / ((c i (n+1) * c' i (n+1) : ℕ) : ℝ)
      = (x i - ((a i (n+1) : ℝ) - b i (n+1)) / c i (n+1))
        - (y i - ((a' i (n+1) : ℝ) - b' i (n+1)) / c' i (n+1)) := by
    push_cast; (field_simp <;> ring)
  have hp : (1 : ℝ) / 2 ^ n = 1 / 2 ^ (n+1) + 1 / 2 ^ (n+1) := by rw [pow_succ]; ring
  refine (le_of_eq (congrArg abs e)).trans ?_
  have u1 := abs_le.1 h1; have u2 := abs_le.1 h1'
  rw [hp, abs_le]; constructor <;> linarith [u1.1, u1.2, u2.1, u2.2]

theorem absbd {x : ℝ} {a b c n : ℕ} (h0 : 0 < c) (h : |x - ((a : ℝ) - b) / c| ≤ 1 / 2 ^ n) :
    |x| ≤ a + b + 1 := by
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast h0
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : (1 : ℝ) / 2 ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have h2 : |((a : ℝ) - b) / c| ≤ a + b := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < c), div_le_iff₀ (by linarith)]
    have : |(a : ℝ) - b| ≤ a + b := by rw [abs_le]; constructor <;> linarith
    nlinarith [mul_nonneg (add_nonneg ha hb) (sub_nonneg.2 hc)]
  have := abs_sub_abs_le_abs_sub x (((a : ℝ) - b) / c)
  linarith

theorem CompSeq.mul {x y : ℕ → ℝ} (hx : CompSeq x) (hy : CompSeq y) : CompSeq fun i => x i * y i := by
  obtain ⟨a, b, c, ha, hb, hc, h⟩ := hx
  obtain ⟨a', b', c', ha', hb', hc', h'⟩ := hy
  let K : ℕ → ℕ := fun i => a i 0 + b i 0 + 1
  let K' : ℕ → ℕ := fun i => a' i 0 + b' i 0 + 1
  let m : ℕ → ℕ → ℕ := fun i n => n + (K i + K' i)
  have z : ∀ {g : ℕ → ℕ → ℕ}, Computable₂ g → Computable fun p : ℕ × ℕ => g p.1 0 :=
    fun hg => hg.comp Computable.fst (Computable.const 0)
  have hm : Computable fun p : ℕ × ℕ => m p.1 p.2 :=
    cadd Computable.snd (cadd (cadd (cadd (z ha) (z hb)) (Computable.const 1))
      (cadd (cadd (z ha') (z hb')) (Computable.const 1)))
  have t : ∀ {g : ℕ → ℕ → ℕ}, Computable₂ g → Computable fun p : ℕ × ℕ => g p.1 (m p.1 p.2) :=
    fun hg => hg.comp Computable.fst hm
  refine ⟨fun i n => a i (m i n) * a' i (m i n) + b i (m i n) * b' i (m i n),
    fun i n => a i (m i n) * b' i (m i n) + b i (m i n) * a' i (m i n),
    fun i n => c i (m i n) * c' i (m i n),
    cadd (cmul (t ha) (t ha')) (cmul (t hb) (t hb')), cadd (cmul (t ha) (t hb')) (cmul (t hb) (t ha')),
    cmul (t hc) (t hc'), fun i n => ?_⟩
  obtain ⟨h0, h1⟩ := h i (m i n)
  obtain ⟨h0', h1'⟩ := h' i (m i n)
  refine ⟨Nat.mul_pos h0 h0', ?_⟩
  have bx : |x i| ≤ K i := by have := absbd (h i 0).1 (h i 0).2; simpa [K] using this
  have byy : |y i| ≤ K' i := by have := absbd (h' i 0).1 (h' i 0).2; simpa [K'] using this
  set M := m i n with hM
  set p : ℝ := ((a i M : ℝ) - b i M) / c i M
  set q : ℝ := ((a' i M : ℝ) - b' i M) / c' i M
  have c0 : (c i M : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have c0' : (c' i M : ℝ) ≠ 0 := by exact_mod_cast h0'.ne'
  have e : x i * y i - (((a i M * a' i M + b i M * b' i M : ℕ) : ℝ)
      - ((a i M * b' i M + b i M * a' i M : ℕ) : ℝ)) / ((c i M * c' i M : ℕ) : ℝ)
      = x i * (y i - q) + (x i - p) * y i - (x i - p) * (y i - q) := by
    simp only [p, q]; push_cast; (field_simp <;> ring)
  have hD : (0 : ℝ) < 1 / 2 ^ M := by positivity
  have hD1 : (1 : ℝ) / 2 ^ M ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have key : ((K i : ℝ) + K' i + 1) * (1 / 2 ^ M) ≤ 1 / 2 ^ n := by
    have : ((K i + K' i + 1 : ℕ) : ℝ) ≤ ((2 ^ (K i + K' i) : ℕ) : ℝ) := by
      exact Nat.cast_le.2 (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    push_cast at this
    have hM' : (2 : ℝ) ^ M = 2 ^ n * 2 ^ (K i + K' i) := pow_add (2 : ℝ) n (K i + K' i)
    rw [hM', mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc ((K i : ℝ) + K' i + 1) * 2 ^ n ≤ 2 ^ (K i + K' i) * 2 ^ n := by gcongr
      _ = _ := mul_comm _ _
  refine (le_of_eq (congrArg abs e)).trans ?_
  have t1 : |x i * (y i - q)| ≤ K i * (1 / 2 ^ M) := by
    rw [abs_mul]; exact mul_le_mul bx h1' (abs_nonneg _) (Nat.cast_nonneg _)
  have t2 : |(x i - p) * y i| ≤ K' i * (1 / 2 ^ M) := by
    have := mul_le_mul byy h1 (abs_nonneg _) (Nat.cast_nonneg _)
    rw [abs_mul]; linarith [mul_comm |x i - p| |y i|]
  have t3 : |(x i - p) * (y i - q)| ≤ 1 / 2 ^ M := by
    rw [abs_mul]
    calc _ ≤ 1 / 2 ^ M * (1 / 2 ^ M) := mul_le_mul h1 h1' (abs_nonneg _) hD.le
      _ ≤ 1 * (1 / 2 ^ M) := by gcongr
      _ = _ := one_mul _
  rw [abs_le] at t1 t2 t3 ⊢
  constructor <;> nlinarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

/-- Left side of the integer test for the number i: s terms of the listed sum, accuracy 2^-n. -/
def lhs (A b : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (i s n : ℕ) : ℕ :=
  A 0 n + 2 + (∑ k ∈ range s, (b (f k) n + 2)) + (b i n + 2)
/-- Right side of the integer test. -/
def rhs (B a : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (i s n : ℕ) : ℕ :=
  B 0 n + (∑ k ∈ range s, a (f k) n) + a i n
/-- The integer test: i is one of the finitely many exceptions, or "i is not listed after step s". -/
def tst (A B a b : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (i0 s0 i j : ℕ) : Bool :=
  decide (i < i0) ||
    decide (lhs A b f i (s0 + j.unpair.1) j.unpair.2 < rhs B a f i (s0 + j.unpair.1) j.unpair.2)

theorem clhs {A b : ℕ → ℕ → ℕ} {f : ℕ → ℕ} (hA : Computable₂ A) (hb : Computable₂ b) (hf : Computable f)
    {i s n : α → ℕ} (hi : Computable i) (hs : Computable s) (hn : Computable n) :
    Computable fun x => lhs A b f (i x) (s x) (n x) := by
  have h1 : Computable₂ fun (x : α) (k : ℕ) => b (f k) (n x) + 2 :=
    cadd (hb.comp (hf.comp Computable.snd) (hn.comp Computable.fst)) (Computable.const 2)
  have h2 : Computable fun x => A 0 (n x) + 2 := cadd (hA.comp (Computable.const 0) hn) (Computable.const 2)
  have h3 : Computable fun x => b (i x) (n x) + 2 := cadd (hb.comp hi hn) (Computable.const 2)
  exact cadd (cadd h2 (csum h1 hs)) h3

theorem crhs {B a : ℕ → ℕ → ℕ} {f : ℕ → ℕ} (hB : Computable₂ B) (ha : Computable₂ a) (hf : Computable f)
    {i s n : α → ℕ} (hi : Computable i) (hs : Computable s) (hn : Computable n) :
    Computable fun x => rhs B a f (i x) (s x) (n x) := by
  have h1 : Computable₂ fun (x : α) (k : ℕ) => a (f k) (n x) :=
    ha.comp (hf.comp Computable.snd) (hn.comp Computable.fst)
  have h2 : Computable fun x => B 0 (n x) := hB.comp (Computable.const 0) hn
  have h3 : Computable fun x => a (i x) (n x) := ha.comp hi hn
  exact cadd (cadd h2 (csum h1 hs)) h3

theorem ctst {A B a b : ℕ → ℕ → ℕ} {f : ℕ → ℕ} (hA : Computable₂ A) (hB : Computable₂ B)
    (ha : Computable₂ a) (hb : Computable₂ b) (hf : Computable f) (i0 s0 : ℕ) :
    Computable₂ (tst A B a b f i0 s0) := by
  have hs : Computable fun p : ℕ × ℕ => s0 + p.2.unpair.1 :=
    cadd (Computable.const s0) (Computable.fst.comp (Computable.unpair.comp Computable.snd))
  have hn : Computable fun p : ℕ × ℕ => p.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have h1 : Computable fun p : ℕ × ℕ => decide (p.1 < i0) := clt Computable.fst (Computable.const i0)
  have h2 := clt (clhs hA hb hf Computable.fst hs hn) (crhs hB ha hf Computable.fst hs hn)
  exact cor h1 h2

/-- A late term of a convergent sum is at most the remainder, if the late terms are nonnegative. -/
theorem tail_le {f : ℕ → ℕ} {x : ℕ → ℝ} {σ : ℝ} (hσ : HasSum (fun k => x (f k)) σ) {s0 : ℕ}
    (hp : ∀ j, s0 ≤ j → 0 ≤ x (f j)) {s k : ℕ} (hs : s0 ≤ s) (hk : s ≤ k) :
    x (f k) ≤ σ - ∑ j ∈ range s, x (f j) := by
  have hk' : k ∉ range s := fun h => absurd (mem_range.1 h) (not_lt.2 hk)
  have h0 : ∑ j ∈ insert k (range s), x (f j) ≤ σ := by
    refine sum_le_hasSum (insert k (range s)) (fun j hj => hp j (hs.trans ?_)) hσ
    by_contra hlt
    exact hj (mem_insert_of_mem (mem_range.2 (not_le.1 hlt)))
  rw [sum_insert hk'] at h0
  linarith

/-- The partial sums of the integer approximations. -/
theorem est {a b : ℕ → ℕ → ℕ} {x : ℕ → ℝ} (hab : ∀ i n, |x i * 2 ^ n - ((a i n : ℝ) - b i n)| ≤ 2)
    (f : ℕ → ℕ) (n s : ℕ) : -(∑ k ∈ range s, x (f k)) * 2 ^ n
        ≤ (∑ k ∈ range s, ((b (f k) n : ℝ) + 2)) - ∑ k ∈ range s, (a (f k) n : ℝ) ∧
      (∑ k ∈ range s, ((b (f k) n : ℝ) + 2)) - ∑ k ∈ range s, (a (f k) n : ℝ)
        ≤ -(∑ k ∈ range s, x (f k)) * 2 ^ n + 4 * s := by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨h1, h2⟩ := abs_le.1 (hab (f s) n)
    obtain ⟨i1, i2⟩ := ih
    simp only [sum_range_succ]; push_cast
    constructor <;> linarith

/-- The test succeeds for some s and n when the value at i is positive. -/
theorem test_true {A B a b : ℕ → ℕ → ℕ} {x : ℕ → ℝ} {σ : ℝ}
    (hab : ∀ i n, |x i * 2 ^ n - ((a i n : ℝ) - b i n)| ≤ 2)
    (hAB : ∀ n, |σ * 2 ^ n - ((A 0 n : ℝ) - B 0 n)| ≤ 2) {f : ℕ → ℕ}
    (hσ : HasSum (fun k => x (f k)) σ) (s0 : ℕ) {i : ℕ} (vi : 0 < x i) :
    ∃ s n, s0 ≤ s ∧ lhs A b f i s n < rhs B a f i s n := by
  have hlt : σ - x i / 2 < σ := by linarith
  obtain ⟨s, hs1, hs2⟩ := ((hσ.tendsto_sum_nat.eventually (lt_mem_nhds hlt)).and
    (eventually_ge_atTop s0)).exists
  have hs1' : σ - x i / 2 < ∑ k ∈ range s, x (f k) := hs1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((4 * (s : ℝ) + 8) / (x i / 2)) (one_lt_two : (1 : ℝ) < 2)
  rw [div_lt_iff₀ (by linarith)] at hn
  refine ⟨s, n, hs2, ?_⟩
  obtain ⟨e1, e1'⟩ := abs_le.1 (hAB n)
  obtain ⟨e2, e2'⟩ := abs_le.1 (hab i n)
  have e3 := (est hab f n s).2
  have hP : (0 : ℝ) < 2 ^ n := by positivity
  have e4 := mul_lt_mul_of_pos_right hs1' hP
  have : ((lhs A b f i s n : ℕ) : ℝ) < ((rhs B a f i s n : ℕ) : ℝ) := by
    simp only [lhs, rhs]; push_cast; linarith
  exact_mod_cast this

/-- The test never succeeds at a number that is listed only after step s. -/
theorem test_false {A B a b : ℕ → ℕ → ℕ} {x : ℕ → ℝ} {σ : ℝ}
    (hab : ∀ i n, |x i * 2 ^ n - ((a i n : ℝ) - b i n)| ≤ 2)
    (hAB : ∀ n, |σ * 2 ^ n - ((A 0 n : ℝ) - B 0 n)| ≤ 2) {f : ℕ → ℕ}
    (hσ : HasSum (fun k => x (f k)) σ) {s0 : ℕ} (hp : ∀ j, s0 ≤ j → 0 ≤ x (f j)) {s k n : ℕ}
    (hs : s0 ≤ s) (hk : s ≤ k) : ¬ lhs A b f (f k) s n < rhs B a f (f k) s n := by
  intro h
  have h' : ((lhs A b f (f k) s n : ℕ) : ℝ) < ((rhs B a f (f k) s n : ℕ) : ℝ) := by exact_mod_cast h
  simp only [lhs, rhs] at h'; push_cast at h'
  obtain ⟨e1, e1'⟩ := abs_le.1 (hAB n)
  obtain ⟨e2, e2'⟩ := abs_le.1 (hab (f k) n)
  have e3 := (est hab f n s).1
  have hP : (0 : ℝ) < 2 ^ n := by positivity
  have e6 := mul_le_mul_of_nonneg_right (tail_le hσ hp hs hk) hP.le
  linarith

/-- A listed set with a computable bound for the time of listing is decidable. -/
theorem bounded_range {f T : ℕ → ℕ} (hf : Computable f) (hT : Computable T)
    (h : ∀ i, i ∈ Set.range f ↔ ∃ k < T i, f k = i) : ComputablePred fun i => i ∈ Set.range f := by
  have h1 : Computable₂ fun (i k : ℕ) => 1 - ((f k - i) + (i - f k)) :=
    csub (Computable.const 1) (cadd (csub (hf.comp Computable.snd) Computable.fst)
      (csub Computable.fst (hf.comp Computable.snd)))
  have h2 : Computable fun i => decide (0 < ∑ k ∈ range (T i), (1 - ((f k - i) + (i - f k)))) :=
    clt (Computable.const 0) (csum h1 hT)
  refine ComputablePred.computable_iff.2 ⟨_, h2, ?_⟩
  funext i
  refine propext ((h i).trans (Iff.trans ?_ decide_eq_true_iff.symm))
  rw [Finset.sum_pos_iff]
  constructor
  · rintro ⟨k, hk, e⟩; exact ⟨k, mem_range.2 hk, by omega⟩
  · rintro ⟨k, hk, e⟩; exact ⟨k, mem_range.1 hk, by omega⟩

/-- Lemma 3 ("not yet listed"). If the sum of a computable sequence v over the listed set is a
computable number and v is positive with finitely many exceptions, then the listed set is decidable. -/
theorem core {f : ℕ → ℕ} (hf : Computable f) (inj : Function.Injective f) {v : ℕ → ℝ}
    (hv : CompSeq v) (pos : ∀ᶠ i in atTop, 0 < v i) {σ : ℝ}
    (hσ : HasSum (fun k => v (f k)) σ) (hσc : CompReal σ) :
    ComputablePred fun i => i ∈ Set.range f := by
  obtain ⟨a, b, ha, hb, hab⟩ := hv.dyadic
  obtain ⟨A, B, hA, hB, hAB0⟩ := CompSeq.dyadic hσc
  have hAB : ∀ n, |σ * 2 ^ n - ((A 0 n : ℝ) - B 0 n)| ≤ 2 := fun n => hAB0 0 n
  obtain ⟨i0, hi0⟩ := eventually_atTop.1 pos
  obtain ⟨s0, hs0⟩ := eventually_atTop.1 (inj.nat_tendsto_atTop.eventually_ge_atTop i0)
  have hp : ∀ j, s0 ≤ j → 0 ≤ v (f j) := fun j hj => (hi0 _ (hs0 j hj)).le
  have wit : ∀ i, ∃ j, tst A B a b f i0 s0 i j = true := by
    intro i
    by_cases h : i < i0
    · exact ⟨0, by simp [tst, h]⟩
    · obtain ⟨s, n, hs, hlt⟩ := test_true hab hAB hσ s0 (hi0 i (not_lt.1 h))
      refine ⟨Nat.pair (s - s0) n, ?_⟩
      have e : s0 + (s - s0) = s := by omega
      simp only [tst, Nat.unpair_pair, e, hlt, decide_true, Bool.or_true]
  obtain ⟨g, hg, hgt⟩ := search (ctst hA hB ha hb hf i0 s0) wit
  have hT : Computable fun i => s0 + (g i).unpair.1 :=
    cadd (Computable.const s0) (Computable.fst.comp (Computable.unpair.comp hg))
  refine bounded_range hf hT fun i => ?_
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_, rfl⟩
    by_contra hlt
    have hkS : s0 + (g (f k)).unpair.1 ≤ k := not_lt.1 hlt
    have hge : i0 ≤ f k := hs0 k ((Nat.le_add_right _ _).trans hkS)
    have ht := hgt (f k)
    simp only [tst, Bool.or_eq_true, decide_eq_true_eq] at ht
    rcases ht with h | h
    · omega
    · exact test_false hab hAB hσ hp (Nat.le_add_right _ _) hkS h
  · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩

theorem compReal_zero : CompReal 0 :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 1, Computable.const 0, Computable.const 0, Computable.const 1,
    fun _ n => ⟨one_pos, by simp⟩⟩

/-- Theorem 6(a), hard direction: a computable partition function decides the topology. -/
theorem partition_function {f : ℕ → ℕ} (hf : Computable f) (inj : Function.Injective f) {w : ℕ → ℝ}
    (hw : CompSeq w) (pos : ∀ i, 0 < w i) {Z : ℝ} (hZ : HasSum (fun k => w (f k)) Z)
    (hS : ¬ ComputablePred fun i => i ∈ Set.range f) : ¬ CompReal Z :=
  fun h => hS (core hf inj hw (Eventually.of_forall pos) hZ h)

/-- Theorem 6(b), hard direction: the mean of an observable that exceeds its mean for all but finitely many triangulations. -/
theorem mean_not_computable {f : ℕ → ℕ} (hf : Computable f) (inj : Function.Injective f) {w O : ℕ → ℝ}
    (hw : CompSeq w) (hO : CompSeq O) (pos : ∀ i, 0 < w i) {Z E : ℝ}
    (hZ : HasSum (fun k => w (f k)) Z) (hE : HasSum (fun k => O (f k) * w (f k)) E)
    (big : ∀ᶠ i in atTop, E / Z < O i)
    (hS : ¬ ComputablePred fun i => i ∈ Set.range f) : ¬ CompReal (E / Z) := by
  intro h
  have hZ0 : 0 < Z := (pos (f 0)).trans_le (le_hasSum hZ 0 fun j _ => (pos _).le)
  have h1 : HasSum (fun k => (O (f k) - E / Z) * w (f k)) 0 := by
    have := hE.sub (hZ.mul_left (E / Z))
    rw [div_mul_cancel₀ _ hZ0.ne', sub_self] at this
    simpa only [sub_mul] using this
  exact hS (core hf inj ((hO.sub h).mul hw)
    (big.mono fun i hi => mul_pos (sub_pos.2 hi) (pos i)) h1 compReal_zero)

/-- Theorem 6(b), hard direction, for observables below their mean, for instance the indicator of "volume at most n". -/
theorem mean_not_computable' {f : ℕ → ℕ} (hf : Computable f) (inj : Function.Injective f) {w O : ℕ → ℝ}
    (hw : CompSeq w) (hO : CompSeq O) (pos : ∀ i, 0 < w i) {Z E : ℝ}
    (hZ : HasSum (fun k => w (f k)) Z) (hE : HasSum (fun k => O (f k) * w (f k)) E)
    (small : ∀ᶠ i in atTop, O i < E / Z)
    (hS : ¬ ComputablePred fun i => i ∈ Set.range f) : ¬ CompReal (E / Z) := by
  intro h
  have hZ0 : 0 < Z := (pos (f 0)).trans_le (le_hasSum hZ 0 fun j _ => (pos _).le)
  have h1 : HasSum (fun k => (E / Z - O (f k)) * w (f k)) 0 := by
    have := (hZ.mul_left (E / Z)).sub hE
    rw [div_mul_cancel₀ _ hZ0.ne', sub_self] at this
    simpa only [sub_mul] using this
  exact hS (core hf inj ((CompSeq.sub h hO).mul hw)
    (small.mono fun i hi => mul_pos (sub_pos.2 hi) (pos i)) h1 compReal_zero)

/-- From the first representatives to the equivalence relation (homeomorphism). -/
theorem reps_decide {E : ℕ → ℕ → Prop} (hE : Equivalence E) {e : ℕ → ℕ × ℕ} (he : Computable e)
    (hl : ∀ i j, E i j ↔ (i, j) ∈ Set.range e) (hR : ComputablePred fun i => ∀ j < i, ¬ E j i) :
    ComputablePred fun p : ℕ × ℕ => E p.1 p.2 := by
  classical
  obtain ⟨r, hr, hr'⟩ := ComputablePred.computable_iff.1 hR
  have hr'' : ∀ i, r i = true ↔ ∀ j < i, ¬ E j i := fun i => (iff_of_eq (congrFun hr' i)).symm
  let test : ℕ → ℕ → Bool := fun i t => decide ((e t).1 = i) && r (e t).2
  have ht : Computable₂ test :=
    cand (ceq (Computable.fst.comp (he.comp Computable.snd)) Computable.fst)
      (hr.comp (Computable.snd.comp (he.comp Computable.snd)))
  have wit : ∀ i, ∃ t, test i t = true := by
    intro i
    have hex : ∃ j, E i j := ⟨i, hE.refl i⟩
    obtain ⟨t, h⟩ := (hl i (Nat.find hex)).1 (Nat.find_spec hex)
    refine ⟨t, ?_⟩
    have : r (Nat.find hex) = true := (hr'' _).2 fun j hj hEj =>
      Nat.find_min hex hj (hE.trans (Nat.find_spec hex) (hE.symm hEj))
    simp [test, h, this]
  obtain ⟨g, hg, hgt⟩ := search ht wit
  let rep : ℕ → ℕ := fun i => (e (g i)).2
  have hrep : Computable rep := Computable.snd.comp (he.comp hg)
  have h1 : ∀ i, E i (rep i) ∧ r (rep i) = true := fun i => by
    have := hgt i
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨(hl _ _).2 ⟨g i, Prod.ext this.1 rfl⟩, this.2⟩
  refine ComputablePred.computable_iff.2 ⟨fun p => decide (rep p.1 = rep p.2),
    ceq (hrep.comp Computable.fst) (hrep.comp Computable.snd), ?_⟩
  funext p
  refine propext (Iff.trans ?_ decide_eq_true_iff.symm)
  constructor
  · intro h
    have h2 : E (rep p.1) (rep p.2) := hE.trans (hE.symm (h1 p.1).1) (hE.trans h (h1 p.2).1)
    rcases lt_trichotomy (rep p.1) (rep p.2) with hlt | heq | hgt'
    · exact absurd h2 ((hr'' _).1 (h1 p.2).2 _ hlt)
    · exact heq
    · exact absurd (hE.symm h2) ((hr'' _).1 (h1 p.1).2 _ hgt')
  · intro h
    exact hE.trans (h1 p.1).1 (by rw [h]; exact hE.symm (h1 p.2).1)

/-- Theorem 13 for W: every class counted once, at its first member. f lists the members that are not first. -/
theorem once_not_computable {E : ℕ → ℕ → Prop} (hE : Equivalence E) {e : ℕ → ℕ × ℕ} (he : Computable e)
    (hl : ∀ i j, E i j ↔ (i, j) ∈ Set.range e) {f : ℕ → ℕ} (hf : Computable f)
    (inj : Function.Injective f) (hfR : ∀ i, i ∈ Set.range f ↔ ¬ ∀ j < i, ¬ E j i) {w : ℕ → ℝ}
    (hw : CompSeq w) (pos : ∀ i, 0 < w i) {X W : ℝ} (hX : HasSum w X) (hXc : CompReal X)
    (hW : HasSum (Set.indicator {i | ∀ j < i, ¬ E j i} w) W)
    (hU : ¬ ComputablePred fun p : ℕ × ℕ => E p.1 p.2) : ¬ CompReal W := by
  intro hWc
  refine hU (reps_decide hE he hl ?_)
  have h1 : HasSum (fun i => w i - Set.indicator {i | ∀ j < i, ¬ E j i} w i) (X - W) := hX.sub hW
  have h2 : HasSum (fun k => w (f k)) (X - W) := by
    have h3 := (inj.hasSum_iff (f := fun i => w i - Set.indicator {i | ∀ j < i, ¬ E j i} w i)
      (fun i hi => by
        have : i ∈ {i | ∀ j < i, ¬ E j i} := by
          by_contra hh; exact hi ((hfR i).2 hh)
        simp only [Set.indicator_of_mem this, sub_self])).2 h1
    have e : ((fun i => w i - Set.indicator {i | ∀ j < i, ¬ E j i} w i) ∘ f) = fun k => w (f k) := by
      funext k
      have : f k ∉ {i | ∀ j < i, ¬ E j i} := (hfR (f k)).1 ⟨k, rfl⟩
      simp only [Function.comp, Set.indicator_of_notMem this, sub_zero]
    exact (congrArg (fun F : ℕ → ℝ => HasSum F (X - W)) e).mp h3
  have h4 := core hf inj hw (Eventually.of_forall pos) h2 (CompSeq.sub hXc hWc)
  exact h4.not.of_eq fun i => by rw [hfR i, not_not]

/-- Theorem 16, abstract part: a sum over ALL indices with a computable tail bound is a computable number. -/
theorem total_computable {w : ℕ → ℝ} (hw : CompSeq w) {X : ℝ} {M : ℕ → ℕ} (hM : Computable M)
    (hX : ∀ n, |X - ∑ i ∈ range (M n), w i| ≤ 1 / 2 ^ n) : CompReal X := by
  obtain ⟨a, b, ha, hb, hab⟩ := hw.dyadic
  have hM' : Computable fun p : ℕ × ℕ => M (p.2 + 1) :=
    hM.comp (cadd Computable.snd (Computable.const 1))
  let m : ℕ → ℕ := fun n => n + 1 + (M (n+1) + 1)
  have hm : Computable fun p : ℕ × ℕ => m p.2 :=
    cadd (cadd Computable.snd (Computable.const 1)) (cadd hM' (Computable.const 1))
  have hs : ∀ {g : ℕ → ℕ → ℕ}, Computable₂ g →
      Computable fun p : ℕ × ℕ => ∑ k ∈ range (M (p.2 + 1)), g k (m p.2) := fun {g} hg =>
    csum (h := fun (p : ℕ × ℕ) k => g k (m p.2)) (hg.comp Computable.snd (hm.comp Computable.fst)) hM'
  refine ⟨fun _ n => ∑ k ∈ range (M (n+1)), a k (m n), fun _ n => ∑ k ∈ range (M (n+1)), b k (m n),
    fun _ n => 2 ^ m n, hs ha, hs hb, cpow hm, fun _ n => ⟨pow_pos (by norm_num) _, ?_⟩⟩
  have hP : (0 : ℝ) < 2 ^ m n := by positivity
  have est : ∀ s, |(∑ k ∈ range s, w k) * 2 ^ m n
      - ((∑ k ∈ range s, (a k (m n) : ℝ)) - ∑ k ∈ range s, (b k (m n) : ℝ))| ≤ 2 * s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have h1 := abs_le.1 (hab s (m n)); have h2 := abs_le.1 ih
      simp only [sum_range_succ]; push_cast
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have e1 := est (M (n+1))
  have e2 : (2 * (M (n+1) : ℝ)) / 2 ^ m n ≤ 1 / 2 ^ (n+1) := by
    have h3 : ((M (n+1) : ℕ) : ℝ) ≤ ((2 ^ M (n+1) : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
    push_cast at h3
    have h4 : (2 : ℝ) ^ m n = 2 ^ (n+1) * (2 ^ M (n+1) * 2) := by simp only [m]; rw [pow_add, pow_succ (2 : ℝ) (M (n+1))]
    rw [h4, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 ^ (n+1))
    linarith
  have e3 : |(∑ k ∈ range (M (n+1)), w k)
      - ((∑ k ∈ range (M (n+1)), (a k (m n) : ℝ)) - ∑ k ∈ range (M (n+1)), (b k (m n) : ℝ)) / 2 ^ m n|
      ≤ 1 / 2 ^ (n+1) := by
    refine le_trans ?_ e2
    have h6 : ∀ u v P : ℝ, 0 < P → u - v / P = (u * P - v) / P := fun u v P h => by
      rw [sub_div, mul_div_cancel_right₀ _ h.ne']
    rw [h6 _ _ _ hP, abs_div, abs_of_pos hP]
    exact div_le_div_of_nonneg_right e1 hP.le
  have hp : (1 : ℝ) / 2 ^ n = 1 / 2 ^ (n+1) + 1 / 2 ^ (n+1) := by rw [pow_succ]; ring
  push_cast
  rw [hp]
  exact (abs_sub_le _ _ _).trans (add_le_add (hX (n+1)) e3)

end QGComp
