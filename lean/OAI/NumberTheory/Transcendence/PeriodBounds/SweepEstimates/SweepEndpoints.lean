module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SmoothOscillation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.StepComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Dilation
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.PureStep

/-!
# Endpoints for a sweep

Part of *Arithmetic estimates* G.4 excluding the final reductions.

We use the StepAt order and shortcut by working in just macroscopic depth,
including the passage through the full-band extension. An endpoint far
out in one direction can be replaced by the cold anchor in one calculation;
similarly for hot. Here we do both replacements together by using saturation
of the bracket between two pure reference levels.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Filter Topology LimitStates
open Vec
open scoped Alphabet Kinetic

variable [Digit] {α : Type} {B : Batch α} {t : Therm}

/-! ## Uniform separation by dial -/

@[expose] public def Corral {I : Type} [Finite I] (g : Bond) (k : α → ℝ)
    (x : ComplexBandFamily B t I) : Prop :=
  ∀ᶠ i in B.U, (x i).Maxwell ∧ (x i).Close g (k i)

section

variable {I : Type} [Finite I]
variable {g : Bond} {k : α → ℝ} {x : ComplexBandFamily B t I}

public lemma Corral.good (hx : Corral g k x) : x.Good :=
  ⟨hx.mono fun _ h => tame h.2, hx.mono fun _ h => h.1⟩

public lemma Corral.weaken (hx : Corral g k x) {a : Bond} (ha : g ≤ a) : Corral a k x :=
  hx.mono fun _ h => ⟨h.1, relax h.2 ha⟩

/-- Separation constant. -/
@[expose] public def girth (g : Bond) : ℝ :=
  2 * (g.delay + 1 : ℝ) * Real.log Digit.val

public lemma girth_nonneg (g : Bond) : 0 ≤ girth g := by
  have := Digit.log_base_pos
  unfold girth
  positivity

private def depth (g : Bond) (x : ℝ) : ℕ := ⌈g.delay * x⌉₊

omit [Digit] in
private lemma depth_ready (g : Bond) {r : ℝ} (hr : 1 ≤ r) :
    g.Ready r (depth g r) := by
  rw [Bond.Ready, max_eq_right hr]
  exact Nat.le_ceil _

private lemma depth_twice {r s : ℝ} (hr : 1 ≤ r) (hs : girth g * r ≤ s) :
    (depth g r : ℤ) ≤ -(depth g r : ℤ) + Digit.index s := by
  have ceil : (depth g r : ℝ) ≤ g.delay * r + 1 := Nat.ceil_lt_add_one
    (mul_nonneg (by positivity) (by linarith)) |>.le
  have := Digit.log_base_pos
  rw [← sub_le_iff_le_add', Digit.le_index_iff]
  push_cast
  unfold girth at hs
  linear_combination 2 * Real.log Digit.val * (ceil + hr) + hs

variable [FullBand.BandStepComparison] [B.VanishingBatch] [StateLaws]

private lemma Corral.steps (hx : Corral g k x) (hk : ∀ᶠ i in B.U, 1 ≤ k i) :
    x.obj.HasTail .low (fun i => -depth g (k i)) ∧
    x.obj.HasTail .high (fun i => depth g (k i)) := by
  exact ⟨⟨x, g, hx.good.shows, (hk.and hx).mono fun _ h =>
             (StateSpace.close_tails h.2.2 (depth_ready _ h.1)).1⟩,
         ⟨x, g, hx.good.shows, (hk.and hx).mono fun _ h =>
             (StateSpace.close_tails h.2.2 (depth_ready _ h.1)).2⟩⟩

private lemma rulers (hk : ∀ᶠ i in B.U, 1 ≤ k i) {s : α → ℝ}
    (hs : ∀ᶠ i in B.U, girth g * k i ≤ s i) :
    ∃ lo hi : ComplexBand B t I, lo.Pure ∧ hi.Pure ∧
      ∀ x : ComplexBandFamily B t I, Corral g k x →
        x.obj ∈ Set.Icc lo hi ∧ x.obj.dial s ≤ lo ∧ hi ≤ x.obj.dial (-s) := by
  obtain ⟨lo, hl, -⟩ := FullBand.exists_stepAt (B := B) (t := t) (I := I × Bool)
    (fun i => depth g (k i))
  obtain ⟨hi, hh, -⟩ := FullBand.exists_stepAt (B := B) (t := t) (I := I × Bool)
    (fun i => -depth g (k i))
  have wei : hi.dial s ≤ lo := (hh.dial s).le hl
    ((hk.and hs).mono fun _ h => depth_twice h.1 h.2)
  refine ⟨lo, hi, hl.pure, hh.pure, ?_⟩
  intro x hx
  obtain ⟨h, i⟩ := hx.steps hk
  have below := hl.le_high i (.of_forall fun _ => le_rfl)
  have above := hh.ge_low h (.of_forall fun _ => le_rfl)
  refine ⟨⟨below, above⟩, ((FullBand.dial_le_dial ..).mpr above).trans wei,
    (FullBand.dial_le_dial _ _ s).mp ?_⟩
  rw [FullBand.dial_dial, neg_add_cancel, FullBand.dial_zero]
  exact wei.trans below

public lemma Corral.separate (hx : Corral g k x) {y : ComplexBandFamily B t I} (hy : Corral g k y)
    (hk : ∀ᶠ i in B.U, 1 ≤ k i) {s : α → ℝ}
    (hs : ∀ᶠ i in B.U, girth g * k i ≤ s i) :
    (x.dial s).obj ≤ y.obj ∧ y.obj ≤ (x.dial (-s)).obj := by
  obtain ⟨lo, hi, -, -, h⟩ := rulers (I := I) (t := t) hk hs
  rw [(hx.good.shows.dial s).eq, (hx.good.shows.dial (-s)).eq]
  exact ⟨(h x hx).2.1.trans (h y hy).1.1, (h y hy).1.2.trans (h x hx).2.2⟩

end

/-! ## Saturation in the macroscopic full-band order -/

section
variable [Arena.Facts] {X : α → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

open Obj

/-- The bracket of `a,b` with `x,y` reads the length difference:
one can move `x` downward (or `y` upward) past a pure object
without changing the length readout. -/
private lemma reading {lo hi a b x y : Obj B X} {l u : ℝ} (hu : 0 < u-l)
    (hl : lo.PureOn l u) (hh : hi.PureOn l u)
    (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi)
    (hx : x.Band l u) (hy : y.Band l u)
    (hxl : x ≤ lo) (hhy : hi ≤ y)
    (e : x.sq a - x.sq b = y.sq a - y.sq b) :
    a.length - b.length = 0 := by
  let s := algebraMap ℝ (Ht B.U) (u-l)
  have upper {p q : Obj B X} (h : p ≤ q) :
      bracket p q x y ≤ s * (q.length - p.length) :=
    (bracket_anti h hx.lower _).trans ((bracket_mono h hy.upper _).trans
      (PureOn.bracket_anchors _ _ p q).le)
  have lh := ha.1.trans ha.2
  have lower : s * (hi.length - lo.length) ≤ bracket lo hi x y :=
    (hl.sq_eq hh lh).ge.trans <|
      (bracket_self lo hi).ge.trans <|
        (bracket_anti lh hxl _).trans (bracket_mono lh hhy _)
  have sat {p : Obj B X} (h : p ∈ Set.Icc lo hi) :
      bracket lo p x y = s * (p.length - lo.length) := by
    apply le_antisymm (upper h.1)
    rw [← bracket_add' lo hi x y p] at lower
    linear_combination lower + upper h.2
  have ba : bracket a b x y = 0 := by
    rw [bracket_comm, bracket]
    linear_combination - e / 2
  have s0 : s ≠ 0 := (map_ne_zero _).mpr hu.ne'
  apply (mul_eq_zero.mp (show s * (a.length - b.length) = 0 from ?_)).resolve_left s0
  linear_combination bracket_add' lo b x y a - ba - sat ha + sat hb

end

section

variable [FullBand.Core] [B.VanishingBatch]
variable {I : Type} [Finite I]

private lemma read_full {lo hi a b x y : FullBand B t I} (ht : 0 < t.width)
    (hl : lo.Pure) (hh : hi.Pure)
    (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi)
    (hx : x ≤ lo) (hy : hi ≤ y)
    (e : x.sq a - x.sq b = y.sq a - y.sq b) :
    a.length = b.length := by
  apply sub_eq_zero.mp
  rw [← B.below_zero, ← FullBand.full_length_sub]
  have lift {m : FullBand B t I} (h : m.Pure) : m.full.PureOn t.l t.u := by
    simpa only [FullBand.fullIn_default] using h default
  apply reading ht (lift hl) (lift hh) ha hb (FullBand.full_band x) (FullBand.full_band y) hx hy
  rw [FullBand.full_sq, FullBand.full_sq, FullBand.full_sq, FullBand.full_sq, ← map_sub, ← map_sub, e]

end

/-! ## Log scale and Wing conclusion -/

/-- Soil: convention for a batch, with k itself unaltered. -/
public structure Soil (B : Batch α) (k : α → ℝ) : Prop where
  growth : Tendsto k B.U atTop
  weight : ∀ᶠ i in B.U, B.weight i = (Real.log (k i))⁻¹

variable {k : α → ℝ}

public lemma Soil.eval (h : Soil B k) {f g : α → ℝ} :
    B.eval f = B.eval g ↔ Tendsto (fun i => (f i - g i) / Real.log (k i)) B.U (𝓝 0) := by
  rw [← sub_eq_zero, ← B.eval_sub, B.eval_eq_zero_iff]
  exact tendsto_congr' (h.weight.mono fun i hi =>
    by dsimp only; rw [hi, div_eq_inv_mul])

public lemma Soil.high (h : Soil B k) : ∀ᶠ i in B.U, 1 ≤ k i :=
  h.growth.eventually (eventually_ge_atTop _)

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

public lemma Soil.of_trace {K : LogScale B.U} (wt : B.Trace K) : Soil B K.height :=
  ⟨K.grows, .of_forall wt.weight⟩

/-- Make a batch from k. -/
@[expose] public def ground (U : Ultrafilter α) (A : α → Arena) (k : α → ℝ) : Batch α :=
  ⟨⟨U, fun i => max 0 (Real.log (k i))⁻¹, fun _ => le_max_left ..⟩, A⟩

section

variable {U : Ultrafilter α} (A : α → Arena) (hk : Tendsto k U atTop)
include hk

public lemma ground_soil : Soil (ground U A k) k := by
  refine ⟨hk, ?_⟩
  exact (hk.eventually (eventually_ge_atTop 1)).mono fun i hi =>
    max_eq_right (inv_nonneg.mpr (Real.log_nonneg hi))

@[implicit_reducible, expose] public def ground_fervent [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold] :
    (ground U A k).VanishingBatch where
  weight := ((Real.tendsto_log_atTop.comp hk).inv_tendsto_atTop).congr'
    ((ground_soil A hk).weight.mono fun _ h => h.symm)
  flare := fun i => inferInstanceAs (A i).FlagInterpolation
  fold := fun i => inferInstanceAs (A i).Fold

end

variable [B.VanishingBatch] [Kinetic] [FullBand.BandStepComparison] [∀ i, (B.arena i).Spry] [FirstVariation]

/-- Length conclusion of sweep for pairs resting on one wing. -/
public theorem Wing.length {P : PairGauge} (hP : Matches P) (hk : Soil B k)
    (ht : 0 < t.width) {a b : ComplexBandFamily B t Unit} (h : Wing P B.U k a b) :
    a.obj.length = b.obj.length := by
  obtain ⟨z, ⟨gz, hz⟩, hz'⟩ := h.proxy hP hk.growth
  obtain ⟨ga, ha⟩ := h.fst
  obtain ⟨gb, hb⟩ := h.snd
  let g := ga + (gb + gz)
  have a0 : Corral g k a := Corral.weaken ha (Bond.add_left ..)
  have b0 : Corral g k b := Corral.weaken hb
    ((Bond.add_left gb gz).trans (Bond.add_right ..))
  have z0 : Corral g k z := Corral.weaken hz
    ((Bond.add_right gb gz).trans (Bond.add_right ..))
  let s := fun i => girth g * k i
  obtain ⟨lo, hi, hl, hh, r⟩ := rulers (I := Unit) (t := t) (g := g) hk.high (s := s)
    (.of_forall fun _ => le_rfl)
  apply read_full ht hl hh (r _ a0).1 (r _ b0).1 (r _ z0).2.1 (r _ z0).2.2
  rw [← (z0.good.shows.dial s).sq a0.good.shows, ← (z0.good.shows.dial s).sq b0.good.shows,
    ← (z0.good.shows.dial (-s)).sq a0.good.shows, ← (z0.good.shows.dial (-s)).sq b0.good.shows]
  unfold BandFamily.sq
  rw [← B.eval_sub, ← B.eval_sub, hk.eval]
  exact hz' _ (girth_nonneg g)

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
