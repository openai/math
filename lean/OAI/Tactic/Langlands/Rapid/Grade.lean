module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sparse exponent arithmetic for `eventual_growth`

We use log grades
`c₁ x^a₁ + ⋯ + cₙ x^aₙ + d log x + e loglog x` at positive infinity
for descending positive exponents aᵢ. This file contains proof rules for
adding, scaling and comparing grades. A grade itself is a real function.
-/

@[expose] public section

noncomputable section

namespace OAI.Tactic.Langlands.Rapid

open Real Filter Topology

abbrev Grade := ℝ → ℝ

def power (d : ℝ) : Grade := fun x => x ^ d
def ll : Grade := fun x => log (log x)
def nil : Grade := fun _ => 0
def cons (g : Grade) (a : ℝ) (h : Grade) : Grade := fun x => a * g x + h x

def Big (g : Grade) : Prop := Tendsto g atTop atTop

def Small (g h : Grade) : Prop := Tendsto (fun x => g x / h x) atTop (𝓝 0)

lemma bigPower (d : ℝ) (hd : 0 < d) : Big (power d) := tendsto_rpow_atTop hd
lemma bigLog : Big log := tendsto_log_atTop
lemma bigLl : Big ll := tendsto_log_atTop.comp tendsto_log_atTop

lemma smallPower (d e : ℝ) (h : d < e) : Small (power d) (power e) := by
  apply (tendsto_rpow_neg_atTop (sub_pos.mpr h)).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [neg_sub, Real.rpow_sub hx]; rfl

lemma smallLog (d : ℝ) (hd : 0 < d) : Small log (power d) :=
  (isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero

lemma smallLl : Small ll log :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop

lemma smallLlPower (d : ℝ) (hd : 0 < d) : Small ll (power d) :=
  ((Real.isLittleO_log_id_atTop.comp_tendsto tendsto_log_atTop).trans
    (isLittleO_log_rpow_atTop hd)).tendsto_div_nhds_zero

lemma smallNil (g : Grade) : Small nil g := by
  simp [Small, nil]

lemma smallCons (g : Grade) (a : ℝ) (h i : Grade) (hg : Small g i)
    (hh : Small h i) : Small (cons g a h) i := by
  unfold Small cons
  simp only [add_div, mul_div_assoc]
  unfold Small at hg hh
  simpa using (hg.const_mul a).add hh

lemma bigConsCore {g : Grade} {a : ℝ} {h : Grade} (hg : Big g)
    (hh : Small h g) :
    Tendsto (fun x => cons g a h x / g x) atTop (𝓝 a) := by
  unfold Small at hh
  have t := hh.const_add a
  rw [add_zero] at t
  apply t.congr'
  unfold Big at hg
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with x hx
  rw [cons, add_div, mul_div_cancel_right₀ _ hx.ne']

def Sign (g : Grade) (s : Ordering) : Prop :=
  match s with
  | .eq => g = nil
  | .lt => Big (-g)
  | .gt => Big g

lemma signNil : Sign nil .eq := rfl

lemma signZero (g : Grade) (a : ℝ) (h : Grade) (s : Ordering)
    (ha : a = 0) (hh : Sign h s) : Sign (cons g a h) s := by
  have : cons g a h = h := by ext; simp [cons, ha]
  rwa [this]

lemma signPos (g : Grade) (a : ℝ) (h : Grade) (ha : 0 < a) (hg : Big g) (hh : Small h g) :
    Sign (cons g a h) .gt := by
  apply ((bigConsCore hg hh).pos_mul_atTop ha hg).congr'
  unfold Big at hg
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with x hx
  rw [div_mul_cancel₀ _ hx.ne']

lemma signNeg (g : Grade) (a : ℝ) (h : Grade) (ha : a < 0) (hg : Big g) (hh : Small h g) :
    Sign (cons g a h) .lt := by
  apply ((bigConsCore hg hh).neg.pos_mul_atTop (neg_pos.mpr ha) hg).congr'
  unfold Big at hg
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with x hx
  rw [neg_mul, div_mul_cancel₀ _ hx.ne']
  rfl

def AddG (g h i : Grade) : Prop := ∀ x, g x + h x = i x

lemma addLeft (g : Grade) : AddG nil g g := fun x => zero_add (g x)
lemma addRight (g : Grade) : AddG g nil g := fun x => add_zero (g x)
lemma addConsLeft (g : Grade) (a : ℝ) (h k i : Grade) (p : AddG h k i) :
    AddG (cons g a h) k (cons g a i) := by
  intro x; rw [cons, cons, add_assoc, p]
lemma addConsRight (g : Grade) (a : ℝ) (h k i : Grade) (p : AddG h k i) :
    AddG h (cons g a k) (cons g a i) := by
  intro x; rw [cons, cons, add_left_comm, p]
lemma addConsBoth (g f : Grade) (a b : ℝ) (h k i : Grade)
    (e : g = f) (p : AddG h k i) :
    AddG (cons g a h) (cons f b k) (cons g (a+b) i) := by
  intro x; rw [e, cons, cons, cons, add_mul, ← p]; abel

lemma samePower (d e : ℝ) (h : d = e) : power d = power e := congrArg _ h
lemma sameSelf (g : Grade) : g = g := rfl

def Scale (d : ℝ) (g h : Grade) : Prop := ∀ x, d * g x = h x

lemma scaleNil (d : ℝ) : Scale d nil nil := fun _ => mul_zero d

lemma scaleCons (d : ℝ) (g : Grade) (a : ℝ) (h k : Grade) (p : Scale d h k) :
    Scale d (cons g a h) (cons g (d*a) k) := by
  intro x; rw [cons, cons, mul_add, p, mul_assoc]

def SubG (g h i : Grade) : Prop := ∀ x, g x - h x = i x
lemma subBuild (g h k i : Grade) (p : Scale (-1) h k) (q : AddG g k i) :
    SubG g h i := by
  intro x; rw [← q, ← p, neg_one_mul, sub_eq_add_neg]

def Gap (g h : Grade) : Prop := Big (h - g)
def Below (g h : Grade) : Prop := ∀ᶠ x in atTop, g x ≤ h x

lemma lessG (g h i : Grade) (p : SubG g h i) (s : Sign i .lt) : Gap g h := by
  have : h - g = -i := by ext; rw [Pi.sub_apply, Pi.neg_apply, ← p, neg_sub]
  rwa [Gap, this]
lemma greaterG (g h i : Grade) (p : SubG g h i) (s : Sign i .gt) : Gap h g := by
  have : g - h = i := funext p
  rwa [Gap, this]
lemma equalG (g h i : Grade) (p : SubG g h i) (s : Sign i .eq) : g = h := by
  change i = nil at s
  subst i
  exact funext fun x => sub_eq_zero.mp (p x)
lemma belowGap (g h : Grade) (p : Gap g h) : Below g h := by
  unfold Gap Big at p
  filter_upwards [p.eventually (eventually_ge_atTop 0)] with x hx
  exact sub_nonneg.mp hx

lemma belowEq (g h : Grade) (p : g = h) : Below g h := by
  subst h; exact Eventually.of_forall fun _ => le_rfl
lemma belowEqRev (g h : Grade) (p : g = h) : Below h g := belowEq _ _ p.symm

/-! ### Exponent parser proofs -/

structure Ctx (α : Type) where
  l : Filter α
  x : α → ℝ
  tends : Tendsto x l atTop

def ofReal : Ctx ℝ := ⟨atTop, id, tendsto_id⟩
def ofNat : Ctx ℕ := ⟨atTop, Nat.cast, tendsto_natCast_atTop_atTop⟩

variable (α : Type) (c : Ctx α) (p q : α → ℝ) (g h i : Grade)

def Linear : Prop := ∃ D, ∀ᶠ k in c.l, |p k - g (c.x k)| ≤ D

lemma linEq (e : ∀ k, p k = g (c.x k)) : Linear α c p (cons g 1 nil) := by
  refine ⟨0, Eventually.of_forall fun k => ?_⟩
  simp [cons, nil, e]

lemma linX : Linear α c c.x (cons (power 1) 1 nil) :=
  linEq _ _ _ _ fun _ => (rpow_one _).symm
lemma linLog : Linear α c (fun k => log (c.x k)) (cons log 1 nil) :=
  linEq _ _ _ _ fun _ => rfl
lemma linLl : Linear α c (fun k => log (log (c.x k))) (cons ll 1 nil) :=
  linEq _ _ _ _ fun _ => rfl
lemma linRpow (d : ℝ) : Linear α c (fun k => c.x k ^ d) (cons (power d) 1 nil) :=
  linEq _ _ _ _ fun _ => rfl

lemma linPow (n : ℕ) (hp : Linear α c (fun k => c.x k ^ (n : ℝ)) g) :
    Linear α c (fun k => c.x k ^ n) g := by simpa using hp

lemma linBounded (d : ℝ) (hd : d ≤ 0) : Linear α c (fun k => c.x k ^ d) nil := by
  use 1
  filter_upwards [c.tends.eventually (eventually_ge_atTop 1)] with k hk
  rw [nil, sub_zero, abs_of_nonneg (rpow_nonneg (by linarith) _)]
  exact rpow_le_one_of_one_le_of_nonpos hk hd

lemma linConst (d : ℝ) : Linear α c (fun _ => d) nil :=
  ⟨|d|, Eventually.of_forall fun _ => by simp [nil]⟩

lemma linAdd (hp : Linear α c p g) (hq : Linear α c q h) (e : AddG g h i) :
    Linear α c (fun k => p k + q k) i := by
  obtain ⟨C, hc⟩ := hp
  obtain ⟨D, hd⟩ := hq
  use C+D
  filter_upwards [hc, hd] with k hk hk'
  rw [← e, add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add hk hk')

lemma linSub (hp : Linear α c p g) (hq : Linear α c q h) (e : SubG g h i) :
    Linear α c (fun k => p k - q k) i := by
  obtain ⟨C, hc⟩ := hp
  obtain ⟨D, hd⟩ := hq
  use C+D
  filter_upwards [hc, hd] with k hk hk'
  rw [← e, sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add hk hk')

lemma linMul (d : ℝ) (hp : Linear α c p g) (e : Scale d g h) :
    Linear α c (fun k => d * p k) h := by
  obtain ⟨C, hc⟩ := hp
  use |d| * C
  filter_upwards [hc] with k hk
  rw [← e, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

lemma linNeg (hp : Linear α c p g) (e : Scale (-1) g h) :
    Linear α c (fun k => -p k) h := by simpa using linMul α c p g h _ hp e

lemma linMulR (d : ℝ) (hp : Linear α c p g) (e : Scale d g h) :
    Linear α c (fun k => p k * d) h := by
  simpa only [mul_comm d] using linMul α c p g h d hp e

lemma linDiv (d : ℝ) (hp : Linear α c p g) (e : Scale d⁻¹ g h) :
    Linear α c (fun k => p k / d) h := by
  simpa only [div_eq_mul_inv] using linMulR α c p g h _ hp e

end OAI.Tactic.Langlands.Rapid
