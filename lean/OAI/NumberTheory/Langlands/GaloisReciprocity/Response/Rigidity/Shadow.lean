module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Canvas.Kernel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Canvas.CanvasSign
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.FootEstimate

/-!
# Realizations of a calibrated tangent Gram system
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

open Langlands Probability.Langlands

open Canvas PeelGeo

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : Type} [MetricSpace X]

variable {p : X} {b : Bath ι p}
  {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {Y : Type} [MetricSpace Y] [Zero Y]

structure Shadow (g : Graph b M) (D : Canvas ι M Y) (S : Vec ι → Prop) : Prop where
  pair (v w : M) {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    pairing (D.T v x) (D.T w y) = (g.line v x).tpair (g.line w y) p
  neg {e f} (he : S e) (hf : S f) :
    pairing (D.minus e) (D.minus f) =
      (b.plus (-Herm.square e)).tpair (b.plus (-Herm.square f)) p
  mixed (v : M) {x} (hx : x ≠ 0) {f} (hf : S f) :
    pairing (D.T v x) (D.minus f) = (g.line v x).tpair (b.plus (-Herm.square f)) p

namespace Shadow

variable {g : Graph b M} {D : Canvas ι M Y} {S : Vec ι → Prop} (h : Shadow g D S)
include h

lemma projective : D.Projective := by
  intro v x hx a ha
  have hy := smul_ne_zero ha hx
  apply eq_of_gram
  rw [h.pair _ _ hy hy, h.pair _ _ hx hx, h.pair _ _ hy hx, line_scale g _ hx ha]
  linarith

variable [PeelGeo] [CAT0 X] [CompleteSpace X]
  (hc : ∀ v, ‖v‖ = 1 → g.Calibrated v)
include hc

private lemma pure {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    pairing (D.T 0 x) (D.T 0 y) = ‖⟪x, y⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  rw [h.pair _ _ hx hy, line_aux g hy, line_eval g hc 0 hx, real_inner_smul_right,
    Herm.inner_square_square, norm_zero, zero_pow (by decide), zero_add]
  ring

lemma signed [CAT0Cone Y] : D.Signed S := by
  have neg {e f} (he : S e) (hf : S f) :
      pairing (D.minus e) (D.minus f) = ‖⟪e, f⟫_ℂ‖ ^ 2 := by
    rw [h.neg he hf, (geo b).plus, inner_neg_neg, Herm.inner_square_square]
  have mixed (v : M) {x} (hx : x ≠ 0) {f} (hf : S f) :
      pairing (D.T v x) (D.minus f) = -(‖⟪x, f⟫_ℂ‖ ^ 2 / (‖v‖ ^ 2 + ‖x‖ ^ 2)) := by
    rw [h.mixed v hx hf, line_eval g hc _ hx, inner_neg_right, Herm.inner_square_square, neg_div]
  refine ⟨neg, mixed, fun e he => ?_⟩
  by_cases he0 : e = 0
  · subst e
    refine ⟨0, ?_, fun v x hx => ?_, fun f hf => ?_⟩
    · rw [neg he he]; simp
    · rw [mixed v hx he]; simp
    · rw [neg hf he]; simp
  have hp := norm_pos_iff.mpr he0
  refine ⟨dilate (‖e‖ ^ 2) (D.T 0 e), ?_, fun v x hx => ?_, fun f hf => ?_⟩
  · rw [neg he he, pairing_dilate _ _ (sq_nonneg _), pairing_dilate_right _ _ (sq_nonneg _),
      h.pure hc he0 he0]
    field_simp
  · rw [mixed v hx he, pairing_dilate_right _ _ (sq_nonneg _), h.pair _ _ hx he0, line_aux g he0,
      line_eval g hc _ hx, real_inner_smul_right, Herm.inner_square_square]
    field_simp
  · rw [neg hf he, pairing_dilate_right _ _ (sq_nonneg _), pairing_comm, mixed _ he0 hf,
      norm_inner_symm e f, norm_zero, zero_pow (by decide), zero_add]
    field_simp

end Shadow

/-- Any realization of the full tangent Gram system in a complete cone. -/
structure Scene (p : X) where
  Y : Type
  [metric : MetricSpace Y]
  [zero : Zero Y]
  [cone : CAT0Cone Y]
  [complete : CompleteSpace Y]
  tan : Tits X → Y
  pair (x y) : pairing (tan x) (tan y) = x.tpair y p
  sq (x) : pairing (tan x) (tan x) = dist x 0 ^ 2

attribute [instance] Scene.metric Scene.zero Scene.cone Scene.complete

namespace Scene

variable (s : Scene p)

def canvas (g : Graph b M) : Canvas ι M s.Y where
  T v x := s.tan (g.line v x)
  minus e := s.tan (b.plus (-Herm.square e))

lemma shadow (g : Graph b M) : Shadow g (s.canvas g) (fun _ => True) := by
  constructor
  · intro v w x y _ _; exact s.pair _ _
  · intro e f _ _; exact s.pair _ _
  · intro v x _ f _; exact s.pair _ _

variable [PeelGeo] [CAT0 X] [CompleteSpace X] [Translation] [Theory]
  {g : Graph b M} (dim : 4 ≤ Fintype.card ι) (hc : ∀ v, ‖v‖ = 1 → g.Calibrated v)
include dim hc

lemma full : (s.canvas g).Full := by
  have h := s.shadow g
  have hl := Translation.laws (h.signed hc)
  have hr : (s.canvas g).Raw := by
    refine ⟨hl.expand, fun v x hx => ?_, ?_, ?_, h.pure hc⟩
    · exact (s.sq _).trans (line_sq g v hx)
    · intro v hv x y li ho
      exact (s.pair _ _).trans (Theory.orthogonal g _ (hc _ hv) li ho)
    · intro v hv c x hc' he
      rw [h.pair _ _ hc' (foot_ne hc' he)]
      exact line_foot g v (hc v hv) hc' he
  refine ⟨regular hr dim h.projective, h.projective, ?_, ?_⟩
  · intro v w x y hx hy e f he hf
    exact hl.group v w hx hy trivial trivial
  · intro v w x y li
    refine ⟨s.tan (g.ep ![v,w] ![x,y]), ?_, fun a b' hab => ?_⟩
    · rw [s.sq, g.sq _ li]; simp
    · unfold canvas
      simp only [s.pair]
      exact plane_lower g v w li a b' hab

end Scene

/-- The desired tensor pairing after recession. -/
structure Resolved (D : Canvas ι M Y) : Prop where
  reg : D.Regular
  projective : D.Projective
  tensor (v w : M) {e f} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    pairing (D.L v e) (D.L w f) = 2 * (⟪v, w⟫_ℂ * ⟪f, e⟫_ℂ).re

lemma Shadow.resolved [PeelGeo] [CAT0 X] [CompleteSpace X] [Translation] [Theory]
    [CAT0Cone Y] [CompleteSpace Y]
    {g : Graph b M} {D : Canvas ι M Y} (h : Shadow g D (‖·‖ = 1)) (s : Scene p)
    (dim : 4 ≤ Fintype.card ι) (hc : ∀ v, ‖v‖ = 1 → g.Calibrated v) : Resolved D := by
  have hs := s.full dim hc
  have hs' := s.shadow g
  have hr : D.Regular := by
    refine ⟨(Translation.laws (h.signed hc)).expand, ?_⟩
    intro v x y hx hy d hd
    rw [h.pair v v hx hy, ← hs'.pair v v hx hy]
    exact hs.reg.gram v hx hy d hd
  refine ⟨hr,h.projective,?_⟩
  intro v w e f he hf
  rw [← hs.tensor dim v w he hf]
  refine tendsto_nhds_unique_of_eventuallyEq ((hr.tendsto v he).pairing (hr.tendsto w hf))
    ((hs.reg.tendsto v he).pairing (hs.reg.tendsto w hf)) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [hr.r_pair v w he hf ht ht, hs.reg.r_pair v w he hf ht ht,
    h.pair v w (unit_scale_ne he ht) (unit_scale_ne hf ht),
    hs'.pair v w (unit_scale_ne he ht) (unit_scale_ne hf ht)]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
