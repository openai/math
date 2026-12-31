module

public import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.GeometryAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.Echo

import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # The contribution of return -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG Space Euler

variable {k : Type} [Field k] {U T : Space k} {m : ℕ}
namespace Frame
variable (F : Frame m U)

def A : Pic U := -F.x.X.cls
def minusB : Pic U := F.y.X.cls

/-- The two **dual** tangent bundles; x index true. -/
def axes : Bool → QC U
  | true => F.x.X.dual.sheaf.tensor F.x.K
  | false => F.y.X.sheaf.tensor (QC.dual ⟨_, F.y.krk.isBundle⟩)

/-- C computes all top intersections as fundamental cycle does. -/
def Top {d} (C : Cycle U d) : Prop :=
  ∀ a ∈ I U ^ d, integral C a = deg U a

lemma top_fund {d} (u : ProperDim U d) : Top (fund u) := by
  intro a _
  simp [integral, fund, bc_id]

def Normal (C : Cycle U (2*m)) : Prop :=
  integral C (c F.A ^ m * c F.minusB ^ m) = 1

def Rooted : Prop := Blank F.Q (m+1)

def H (a b : ℝ) : R U := a • c F.A + b • c F.minusB

/-- Contact volume after graph (or full incidence) modification.
D = dual line of the subline S, so the exceptional divisor
on graph has class −c₁(D)−A. -/
def recut (f : T ⟶ U) (C : Cycle T (2*m)) (D : QC.Line T)
    (a b t w j : ℝ) : ℝ :=
  volume (fun i => (QC.pull f).obj (F.axes i)) C (fun _ => m)
    (bc f (F.H a b) + t • c (D.cls + Pic.pull f F.A)) (weights w) j

def UnitReturn : Prop :=
  deg F.Z (bc F.z (c F.A ^ m)) = 1

/-- Numerical substitution: pulled back numbers, and −c₁(D)=A
against any other factors in degree. -/
structure Extension.Substitute (R : F.Extension) (h : R.Geometry)
    (hU : ProperDim U (2*m)) : Prop where
  pulled (v : N U) : sage h.goodI (see R.π v) = sage hU v
  exceptional (v : N R.I) :
    sage h.goodI (v * (mark R.D.cls + see R.π (mark F.A))) = 0

structure FullRule (R : F.Extension) : Prop where
  geom : R.Geometry
  pulled (p : Paper U) : score (2*m) (turn R.π p) = score (2*m) p
  exceptional (p : Paper R.I) :
    score (2*m) (p * (.X R.D.cls + turn R.π (.X F.A))) = 0
  unbent (C : Cycle R.I (2*m)) (top : Top C)
      (a b t w j : ℝ) (hw : 0 < w) (hj : 0 ≤ j) :
    F.recut R.π C R.D a b t w j =
      explicitSum m w j (plain m a b)

structure CrossRule (r : F.Regular) : Prop where
  geom : F.Geometry
  normal : F.Normal (fund r.good)
  cross (C : Cycle F.G (2*m)) (top : Top C)
      (a b t w j : ℝ) (hw : 0 < w) (hj : 0 ≤ j) :
    F.recut F.π C F.D a b t w j =
      explicitSum m w j (bent m a b t)
  full (R : F.Extension) : F.FullRule R

structure ReturnRule : Prop where
  rank (i) : (F.axes i).HasRank m
  twoformula (C : Cycle U (2*m)) (n : F.Normal C) (hm : 0 < m)
      (a b w j : ℝ) (hw : 0 < w) (hj : 0 ≤ j) :
    volume F.axes C (fun _ => m) (F.H a b) (weights w) j =
      explicitSum m w j (plain m a b)
  regular (r : F.Regular) (one : F.UnitReturn) : F.CrossRule r

end Frame

/-! ## Proof -/

lemma Axis.peel {Q : QC U} (p : Axis m Q) : Peel Q p.X p.K := .inl ⟨_, _, p.short⟩

variable [HigherAPI] [ProperAPI] [GLengthExact k]

omit [GLengthExact k] in
lemma Cut.degree {f : T ⟶ U} {D : Pic U} (h : Cut f D) {n m : ℕ}
    (u : ProperDim U n) (t : ProperDim T m) (e : n = m + 1) (a : N U) :
    sage u (a * mark D) = sage t (see f a) := by
  obtain ⟨_, _, rfl, r, z⟩ := h.exists_sec
  exact sage_cut _ _ e h.closed r z _

omit [HigherAPI] [ProperAPI] [GLengthExact k] in
private lemma open_outside {f : T ⟶ U} (h : ClosedImm f) : IsOpen (outside f) :=
  h.pt.isClosed_range.isOpen_compl

lemma Split.degree {V : Space k} {f : T ⟶ U} {g : V ⟶ U}
    (h : Split f g m) (u : ProperDim U m)
    (t : ProperDim T m) (v : ProperDim V m) (a : N U) :
    sage u a = sage t (see f a) + sage v (see g a) := by
  refine sage_split _ _ _ h.closed_left h.closed_right ?_ _
  intro p hp
  rcases h.cover p hp with l | r
  · exact .inl ⟨⟨_, open_outside h.closed_right, l, h.left⟩, l⟩
  · exact .inr ⟨⟨_, open_outside h.closed_left, r, h.right⟩, r⟩

namespace Frame
variable {F : Frame m U}

omit [HigherAPI] [ProperAPI] [GLengthExact k] in
lemma normal_iff {C : Cycle U (2*m)} :
    F.Normal C ↔ tally C ((mark F.A)^m * (mark F.minusB)^m) = 1 := by
  rw [Normal, Says.tally_eq]
  rw [two_mul]
  exact ((Says.mark _).pow _).mul ((Says.mark _).pow _)

omit [HigherAPI] [ProperAPI] [GLengthExact k] in
lemma says_H (F : Frame m U) (a b : ℝ) :
    Says 1 (F.H a b) (a • mark F.A + b • mark F.minusB) :=
  ((Says.mark _).smul _).add ((Says.mark _).smul _)

lemma Geometry.debit (g : F.Geometry) (hm : 0 < m) (w : N F.G) :
    sage g.goodG (w * (mark F.D.cls + see F.π (mark F.A))) =
      -sage g.goodE (see F.exc w) := by
  rw [← g.cut.degree g.goodG g.goodE (by omega), ← map_neg, ← mul_neg,
    see_mark, A, map_neg, mark_neg, mark_add, mark_neg, neg_add, neg_neg]

namespace Extension
variable {R : F.Extension}

lemma Geometry.credit (h : R.Geometry) (g : F.Geometry) (hm : 0 < m) (w : N R.V) :
    sage h.goodV (w * see R.vert (mark R.D.cls + see R.π (mark F.A))) =
      sage g.goodE (see R.exc w) := by
  rw [← h.cut.degree h.goodV g.goodE (by omega), see_mark, ← mark_add, see_mark,
    ← map_neg, neg_add, neg_neg, A, map_neg]

lemma Geometry.substitute [SerreAPI] (h : R.Geometry) (g : F.Geometry) (r : F.Regular) :
    Substitute F R h r.good where
  pulled := sage_iso_on r.good h.goodI h.proj g.openZ g.topZ h.off
  exceptional v := by
    have e : see R.graph (mark R.D.cls + see R.π (mark F.A)) =
        mark F.D.cls + see F.π (mark F.A) := by
      rw [map_add, ← see_comp, graph_π, see_mark, Pic.pull_cls, QC.Line.cls_eq R.graphIso]
    rw [h.split.degree h.goodI g.goodG h.goodV, map_mul, map_mul (see R.vert),
      h.credit g r.pos, e, g.debit r.pos, ← see_comp, ← see_comp, R.exc_square,
      neg_add_cancel]

end Extension

variable [Grass.API] [PBPushAPI]

lemma Rooted.x (h : F.Rooted) : Timbre m (F.axes true) (mark F.A) := by
  rw [A, mark_neg]
  exact Blank.east h F.x.peel F.x.krk

lemma Rooted.y (h : F.Rooted) : Timbre m (F.axes false) (mark F.minusB) := by
  rw [minusB, ← neg_neg (mark _)]
  exact Blank.west h F.y.peel F.y.krk

lemma Rooted.duet (h : F.Rooted) :
    Duet m (see F.π (mark F.minusB)) (mark F.D.cls) := by
  obtain ⟨K, r, p⟩ := taut_peel F.y.krk
  have e := ((Blank.pull h _).duet (F.y.peel.pull _) p r).neg.send (see F.into)
  rw [tint, tint, neg_neg, neg_neg, ← Pic.pull_cls, ← see_mark, ← see_comp,
    see_mark F.into, Pic.pull_cls] at e
  exact e

lemma Rooted.echo (h : F.Rooted) (hm : 0 < m) (g : F.Geometry) (one : F.UnitReturn) :
    Echo m (sage g.goodG) (see F.π (mark F.A)) (see F.π (mark F.minusB))
      (mark F.D.cls) (see F.exc) (sage g.goodE) where
  pos := hm
  nil := (h.x.pull _).nil
  duet := h.duet
  exc := g.debit hm
  meet := by
    rw [← see_comp, ← see_comp, exc_π, see_comp, see_comp, see_mark F.z, see_mark F.z,
      A, map_neg, mark_neg, map_neg, neg_neg, g.sameZ]
    rfl
  unit := by
    rw [map_mul, ← map_pow, ← see_comp, exc_π, see_comp, map_pow (see F.exc),
      see_mark F.exc, Pic.pull_cls, exc_D]
    have e := sage_proj g.goodZ g.goodE (F.y.krk.pull F.z) (by omega)
      (.id_horiz _) (see F.z ((mark F.A)^m)) (j := m - 1) (by omega)
    rw [see_id, ite_eq_left rfl, (((Says.mark _).pow _).pull _).top] at e
    exact e.trans one

omit [Grass.API] [PBPushAPI] [HigherAPI] [ProperAPI] [GLengthExact k] in
lemma Top.eq {d} {C : Cycle U d} (h : Top C) (u : ProperDim U d) : tally C = sage u := by
  ext a
  obtain ⟨p,rfl⟩ := ink_onto a
  rw [sage_ink, ← h _ (coeff_mem p d)]
  clear h
  induction C with
  | nil => simp [integral, tally_nil]
  | cons b C ih =>
    rw [tally_cons, ih, see_ink, sage_ink, read_turn, Polynomial.coeff_map]
    simp [integral]

private lemma Rooted.notes (h : F.Rooted) (hm : 0 < m)
    {f : T ⟶ U} {good : ProperDim T (2*m)} {D : QC.Line T}
    {a b t w j : ℝ} (hw : 0 < w) (hj : 0 ≤ j) {k : ℕ → ℕ → ℝ}
    {C : Cycle T (2*m)} (top : Top C)
    (readout : ∀ u v, u ≤ m → v ≤ m →
      sage good (noteValue m (a • see f (mark F.A) + b • see f (mark F.minusB)
        + t • (mark D.cls + see f (mark F.A))) (see f (mark F.A))
        (see f (mark F.minusB)) u v) = k u v) :
    F.recut f C D a b t w j = explicitSum m w j k := by
  refine plane hm (h.x.pull f) (h.y.pull f) _
    (((F.says_H a b).pull f).add ((Says.mark _).smul t)) hw hj ?_
  rw [top.eq good, mark_add, ← see_mark, map_add, map_smul, map_smul]
  exact readout

variable [SerreAPI] [GeometryLaw]

theorem Rooted.rule (h : F.Rooted) : F.ReturnRule where
  rank i := by cases i; exact h.y.rank; exact h.x.rank
  twoformula C n hm a b _ _ hw hj :=
    plane hm h.x h.y C (F.says_H a b) hw hj
      (fun _ _ hu hv => note_plain h.x.nil h.y.nil hu hv (normal_iff.mp n) a b)
  regular r one := by
    have g := GeometryLaw.graph r
    have echo := h.echo r.pos g one
    have n : sage r.good ((mark F.A)^m * (mark F.minusB)^m) = 1 := by
      rw [← sage_iso_on _ g.goodG g.proj g.openZ g.topZ g.off, map_mul, map_pow,
        map_pow, echo.norm]
    refine ⟨g, normal_iff.mpr (by rw [tally_fund]; exact n), ?_, ?_⟩
    · intro C top a b t _ _ hw hj
      exact h.notes r.pos hw hj top (fun _ _ hu hv => echo.note_bent hu hv a b t)
    intro R
    have e := GeometryLaw.incidence R r
    have s := e.substitute g r
    refine ⟨e, ?_, ?_, ?_⟩
    · intro p
      exact s.pulled (ink p)
    · intro p
      change sage e.goodI (ink _) = _
      rw [map_mul,map_add,← see_ink]
      exact s.exceptional _
    intro C top a b t _ _ hw hj
    refine h.notes (good := e.goodI) r.pos hw hj top (fun _ _ hu hv => ?_)
    rw [note_safe s.exceptional]
    exact note_plain (h.x.pull _).nil (h.y.pull _).nil hu hv
      (by rw [← map_pow, ← map_pow, ← map_mul, s.pulled]; exact n) a b

end Frame
end OAI.NumberTheory.Langlands.LatticeModifications.VolCross
