module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.LocalAPI

/-!
Boundaries and invariants for sweeping particles.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep

open ArithmeticGeometry.Langlands


namespace RatDepth

variable {x y : ℝ}

theorem natCast (n : ℕ) : RatDepth (n:ℝ) := ⟨n, by simp⟩
theorem zero : RatDepth 0 := ⟨0, by simp⟩
theorem one : RatDepth 1 := ⟨1, by simp⟩

theorem add (hx : RatDepth x) (hy : RatDepth y) : RatDepth (x + y) := by
  obtain ⟨q, rfl⟩ := hx
  obtain ⟨r, rfl⟩ := hy
  exact ⟨q + r, by simp⟩

theorem sub (hx : RatDepth x) (hy : RatDepth y) : RatDepth (x - y) := by
  obtain ⟨q, rfl⟩ := hx
  obtain ⟨r, rfl⟩ := hy
  exact ⟨q - r, by simp⟩

theorem mul (hx : RatDepth x) (hy : RatDepth y) : RatDepth (x * y) := by
  obtain ⟨q, rfl⟩ := hx
  obtain ⟨r, rfl⟩ := hy
  exact ⟨q * r, by simp⟩

theorem div (hx : RatDepth x) (hy : RatDepth y) : RatDepth (x / y) := by
  obtain ⟨q, rfl⟩ := hx
  obtain ⟨r, rfl⟩ := hy
  exact ⟨q / r, by simp⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : ∀ i ∈ s, RatDepth (f i)) :
    RatDepth (∑ i ∈ s, f i) :=
  sum_induction f RatDepth (fun _ _ => add) zero h

end RatDepth

/-- A board position. Live indices `s`, positions `x`, masses `m`, pairwise
contacts `d` including their own current depths on the diagonal. -/
structure Board (K I : Type) where
  s : Finset I
  x : I → K
  m : I → ℝ
  d : I → I → ℝ

structure Campaign (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] (I : Type) [Fintype I] [Nonempty I] where
  P : Plan p K I
  C : ℝ
  g : ℝ
  sound : P.Sound C g
  hC : 1 ≤ C
  gpos : 0 < g
  tiny : P.start < 1
  val : RatValue p K
  h : ℝ
  hpos : 0 < h
  high : C < h⁻¹
  low : h * Fintype.card I < g
  a : ℝ
  shift : a ^ 2 ≤ (3 * C) ^ 2
  F : ℕ → Finset (K × ℝ) → ℝ
  test : Pressure p P.toMarket h a F

namespace Board

variable {K I : Type} (b : Board K I)

def load (i : I) := ∑ k ∈ b.s, b.d i k * b.m k

def cap (i : I) (v : ℝ) := ∑ k ∈ b.s, min (b.d i k) v * b.m k

def wait (t : ℝ) := b.s.filter (fun i => b.d i i = t)

end Board

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {I : Type} [Fintype I] [Nonempty I]


namespace Campaign

variable (R : Campaign p K I)

def rate (b : Board K I) (j : ℕ) (i : I) :=
  b.d i i + (R.P.price j - b.load i) / b.m i

def cost (b : Board K I) (j : ℕ) :=
  R.F j (orders b.s b.x (R.rate b j))

end Campaign

/-- Invariant at level `j`, depths between `l` and `t`. In particular all future
capped loads are already controlled by their root caps, the main link to the finite
tree's numerical data after particles have moved and merged.

The idea: diagonal plus off-diagonal contacts can only decrease upon finishing.
Upon merger the two rows are identical and so are combined without any change to
load. Nearness to the original roots transports the discretization: off diagonal,
contacts below both waiting depths must equal the original root contact. -/
structure Ready (R : Campaign p K I) (b : Board K I) (j : ℕ) (l t : ℝ) : Prop where
  top : j ≤ R.P.top
  bottom : R.P.stage 0 ≤ l
  ordered : l ≤ t
  stage : t ≤ R.P.stage j
  unit : ∀ {i}, i ∈ b.s → 1 ≤ b.m i
  rational : ∀ {i}, i ∈ b.s → RatDepth (b.m i)
  mass : ∑ k ∈ b.s, b.m k = Fintype.card I
  near : ∀ {i}, i ∈ b.s → Deep p (b.x i - R.P.z i) (b.d i i)
  sep : ∀ {i k}, i ∈ b.s → k ∈ b.s → i ≠ k → Depth p (b.x i - b.x k) (b.d i k)
  nn : ∀ {i k}, i ∈ b.s → k ∈ b.s → 0 ≤ b.d i k
  self : ∀ {i}, i ∈ b.s → b.d i i = l ∨ b.d i i = t
  max : ∀ {i k}, i ∈ b.s → k ∈ b.s → b.d i k ≤ b.d i i
  cap : ∀ {i}, i ∈ b.s → ∀ v : ℝ, 0 ≤ v → v ≤ t → b.cap i v ≤ R.P.load i v

variable {R : Campaign p K I} {b : Board K I} {j : ℕ} {l t : ℝ} {i k : I}

namespace Campaign

variable (R)

lemma cpos : 0 < R.C := zero_lt_one.trans_le R.hC

lemma stage_nonneg (hj : j ≤ R.P.top) : 0 ≤ R.P.stage j :=
  R.sound.stage_nonneg.trans (R.sound.stage_mono _ _ (Nat.zero_le _) hj)

lemma stage_le (hj : j ≤ R.P.top) : R.P.stage j ≤ R.P.start :=
  R.sound.stage_mono _ _ hj le_rfl

lemma start_nonneg : 0 ≤ R.P.start := R.stage_nonneg le_rfl

end Campaign

omit [Fact p.Prime] in
lemma Plan.Sound.price_lo {P : Plan p K I} {C g : ℝ} (s : P.Sound C g)
    (hj : j ≤ P.top) : g ≤ P.price j := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have t := s.stage_nonneg.trans (s.stage_mono _ _ (Nat.zero_le _) hj)
  exact le_trans (le_add_of_nonneg_left (add_nonneg t
    (sum_nonneg fun k _ => le_min (s.pair_nonneg i k) t))) (s.load_le j hj i)

namespace Campaign

variable (R)

lemma price_lo (hj : j ≤ R.P.top) : R.g ≤ R.P.price j := R.sound.price_lo hj

lemma price_pos (hj : j ≤ R.P.top) : 0 < R.P.price j :=
  R.gpos.trans_le (R.price_lo hj)

lemma small : R.h ≤ 1 := by
  by_contra! h
  exact (R.hC.trans_lt R.high).not_ge (inv_le_one_of_one_le₀ h.le)

end Campaign

namespace Ready

variable (r : Ready R b j l t)
include r

lemma pos (hi : i ∈ b.s) : 0 < b.m i := zero_lt_one.trans_le (r.unit hi)

lemma hmul (hi : i ∈ b.s) : R.h * b.m i < R.g := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ R.hpos.le) R.low
  rw [← r.mass]
  exact single_le_sum (fun k hk => (r.pos hk).le) hi

lemma symm (hi : i ∈ b.s) (hk : k ∈ b.s) : b.d i k = b.d k i := by
  rcases eq_or_ne i k with rfl | h
  · rfl
  exact (r.sep hi hk h).unique (r.sep hk hi h.symm).symm

lemma lo : 0 ≤ l := R.sound.stage_nonneg.trans r.bottom

lemma up : 0 ≤ t := r.lo.trans r.ordered

lemma tiny : t < 1 := (r.stage.trans (R.stage_le r.top)).trans_lt R.tiny

lemma lower (hi : i ∈ b.s) : l ≤ b.d i i := by
  rcases r.self hi with h | h
  · exact h.ge
  · rw [h]
    exact r.ordered

lemma upper (hi : i ∈ b.s) (hk : k ∈ b.s) : b.d i k ≤ t := by
  refine (r.max hi hk).trans ?_
  rcases r.self hi with h | h
  · rw [h]
    exact r.ordered
  · exact h.le

lemma load_le (hi : i ∈ b.s) : b.load i ≤ R.P.load i (R.P.stage j) := by
  refine le_trans ?_ ((r.cap hi t r.up le_rfl).trans ?_)
  · exact sum_le_sum fun k hk => by rw [min_eq_left (r.upper hi hk)]
  · exact add_le_add r.stage (sum_le_sum fun _ _ => min_le_min le_rfl r.stage)

lemma load_nonneg (hi : i ∈ b.s) : 0 ≤ b.load i :=
  sum_nonneg fun _ hk => mul_nonneg (r.nn hi hk) (r.pos hk).le

lemma surplus (hi : i ∈ b.s) : R.g ≤ R.P.price j - b.load i := by
  exact le_sub_iff_add_le'.mpr ((add_le_add_left (r.load_le hi) R.g).trans
    (R.sound.load_le j r.top i))

lemma rate_lo (hi : i ∈ b.s) :
    R.P.price j - b.load i ≤ R.rate b j i * b.m i := by
  rw [Campaign.rate, add_mul, div_mul_cancel₀ _ (r.pos hi).ne']
  exact le_add_of_nonneg_left (mul_nonneg (r.nn hi hi) (r.pos hi).le)

lemma dom (hi : i ∈ b.s) : BLine.pt (b.x i) ∈ R.P.dom := by
  apply R.sound.in_dom i
  rw [BLine.pt_apply, dist_eq_norm]
  exact (r.near hi).mono (r.bottom.trans (r.lower hi))

lemma strict (hi : i ∈ b.s) : R.rate b j i ∈ Set.Ioo R.h R.h⁻¹ := by
  have pos := r.pos hi
  have lo : R.h < R.rate b j i := (mul_lt_mul_iff_left₀ pos).mp
    ((r.hmul hi).trans_le ((r.surplus hi).trans (r.rate_lo hi)))
  refine ⟨lo, lt_of_le_of_lt ?_ ((R.sound.price_le j r.top).trans_lt R.high)⟩
  have h : b.d i i * b.m i ≤ b.load i := single_le_sum
    (fun k hk => mul_nonneg (r.nn hi hk) (r.pos hk).le) hi
  refine (le_mul_of_one_le_right (R.hpos.trans lo).le (r.unit hi)).trans ?_
  rw [Campaign.rate, add_mul, div_mul_cancel₀ _ pos.ne']
  linarith only [h]

lemma in_rates (hi : i ∈ b.s) : R.rate b j i ∈ rates R.h :=
  Set.Ioo_subset_Icc_self (r.strict hi)

lemma allowed (hi : i ∈ b.s) : (b.x i, R.rate b j i) ∈ R.P.allows R.h :=
  ⟨r.dom hi, r.in_rates hi⟩

lemma allows {s : Finset I} (hs : s ⊆ b.s) :
    ↑(orders s b.x (R.rate b j)) ⊆ R.P.allows R.h := by
  intro _ h
  obtain ⟨k, hk, rfl⟩ := mem_image.mp h
  exact r.allowed (hs hk)

lemma rate_pos (hi : i ∈ b.s) : 0 < R.rate b j i :=
  R.hpos.trans (r.strict hi).1

lemma level {j' : ℕ} (hj : j' ≤ R.P.top) (ht : t ≤ R.P.stage j') :
    Ready R b j' l t :=
  { r with top := hj, stage := ht }

lemma done (hw : ¬(b.wait t).Nonempty) : Ready R b j l l :=
  { r with
    ordered := le_rfl
    stage := r.ordered.trans r.stage
    self := fun {i} hi => Or.inl ((r.self hi).resolve_right fun he =>
      hw ⟨i, mem_filter.mpr ⟨hi, he⟩⟩)
    cap := fun hi v hv h => r.cap hi v hv (h.trans r.ordered) }

end Ready

lemma Ready.begin_step (r : Ready R b j t t) (h : R.P.stage 0 ≤ l) (hlt : l ≤ t) :
    Ready R b j l t :=
  { r with
    ordered := hlt
    bottom := h
    self := fun hi => Or.inr ((r.self hi).elim id id) }

def errorFactor (C g : ℝ) : ℝ :=
  (2 * C ^ 2 * terminalCoeff C / g + 1) * 2 / g

namespace Campaign

variable (R)

def weight (x : ℝ) : ℝ :=
  errorFactor R.C R.g * R.P.start * Real.exp (32 * x / R.g)

/-- Error potential. -/
def penalty (b : Board K I) : ℝ :=
  ∑ i ∈ b.s, R.weight (b.load i) * b.m i ^ 3

/-- Target bound with error potential. -/
def Bound (b : Board K I) (j : ℕ) (w : ℝ) : Prop :=
  R.cost b j ≤ w + R.penalty b

end Campaign

lemma coeff_pos {C : ℝ} (h : 0 < C) : 0 < terminalCoeff C :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) h

lemma errorFactor_pos {C g : ℝ} (hc : 0 < C) (hg : 0 < g) : 0 < errorFactor C g := by
  have := coeff_pos hc
  unfold errorFactor
  positivity

namespace Campaign

variable (R)

lemma scale_nonneg : 0 ≤ errorFactor R.C R.g * R.P.start :=
  mul_nonneg (errorFactor_pos R.cpos R.gpos).le R.start_nonneg

lemma weight_nonneg (x : ℝ) : 0 ≤ R.weight x :=
  mul_nonneg R.scale_nonneg (Real.exp_pos _).le

lemma weight_mono : Monotone R.weight := fun _ _ h =>
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num)) R.gpos.le)) R.scale_nonneg

lemma single (hj : j ≤ R.P.top) (S : Finset (K × ℝ)) (hS : ↑S ⊆ R.P.allows R.h)
    (x : K) (D : ℝ) (hx : (x, D) ∈ R.P.allows R.h) :
    R.F j (insert (x, D) S) - R.F j S ≤
      (R.P.price j) ^ 2 * terminalCoeff R.C / (2 * D) + R.h := by
  have hD : 0 < D := R.hpos.trans_le hx.2.1
  refine (R.test.single j hj S hS x D hx).trans (add_le_add
    (div_le_div_of_nonneg_right ?_ (by positivity)) le_rfl)
  rw [mul_pow, terminalCoeff, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left R.shift (sq_nonneg _))
    (R.sound.capped j hj x hx.1)

end Campaign

lemma Ready.penalty_nonneg (r : Ready R b j l t) : 0 ≤ R.penalty b :=
  sum_nonneg fun _ hi => mul_nonneg (R.weight_nonneg _) (pow_nonneg (r.pos hi).le _)

/-- Main travel lemma statement. At a fixed price level, transfer a potential
bound upward in depth. -/
def Campaign.Travel (R : Campaign p K I) : Prop :=
  ∀ (j : ℕ), j ≤ R.P.top → ∀ (w l t : ℝ),
    R.P.stage 0 ≤ l → l ≤ t → t ≤ R.P.stage j → RatDepth l → RatDepth t →
      (∀ b, Ready R b j l l → R.Bound b j w) →
        ∀ b, Ready R b j t t → R.Bound b j w

omit [NontriviallyNormedField K] [IsUltrametricDist K] [Fintype I] [Nonempty I]

lemma orders_congr {s : Finset I} {x y : I → K} {f g : I → ℝ}
    (h : ∀ i ∈ s, x i = y i) (e : ∀ i ∈ s, f i = g i) :
    orders s x f = orders s y g :=
  image_congr fun i hi => Prod.ext (h i hi) (e i hi)

lemma orders_insert (s : Finset I) (i : I) (x : I → K) (f : I → ℝ) :
    orders (insert i s) x f = insert (x i, f i) (orders s x f) :=
  image_insert (fun i => (x i, f i)) i s

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep
