module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Crossing.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Angle
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet

/-! # Basis pair of eyes -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open _root_.CategoryTheory DG
variable {I : Type} [Serre.Available.{0}]
namespace Crossing
variable {f : Starlight} {U : UFrame I} (r : Crossing f U)
variable [DayLaw] [Forge.DialLaw]
open Probe

abbrev B₁ := r.left.fol.bill
abbrev B₂ := r.right.fol.bill

abbrev source := (f.years I).beacon r.p (r.F.daylot r.s) r.F r.m
abbrev target := (f.years I).mate r.p (r.F.daylot r.s) r.F r.m r.n

omit [DayLaw] in
lemma src : r.source.Valid r.B₁ (r.F.window r.F) 1 (.id _) :=
  r.old.anchor

lemma tgt : r.target.Valid r.B₂ (r.F.window r.G) 1 r.seeds :=
  inv_one (G := ℝ) ▸
  r.old.mate r.new r.aug (Face.daylot_ok (fun _ => id)) r.old.prod.toSetup

lemma slider : Slider r.B₁ r.B₂ (.id _) r.seeds r.source r.target :=
  r.old.slider r.new r.aug (Face.daylot_ok (fun _ => id)) r.old.prod.toSetup

abbrev tr := r.src.calibrated.pencil
abbrev tr' := r.tgt.calibrated.pencil

abbrev line (w : Qty) := bundle (r.F.daylot r.s).degree (r.F.pack w)

variable {w : Qty}

omit [DayLaw] in
lemma hits (h : r.F.supports w) : r.left.w (r.tr.f.obj (r.line w)) = w := by
  apply (r.left.edict.ok_iff.mp (r.tr.f.obj (r.line w)).ok).approaches.supports.extend_pack.symm.trans
  apply Eq.trans _ h.extend_pack
  apply congrArg _
  apply (r.src.calibrated.label _).trans
  rw [Lab.Stencil.label,r.F.window_mat]
  change 0 + r.F.pack (r.F.extend (r.F.pack w)) = r.F.pack w
  rw [zero_add,h.extend_pack]


lemma hits' (h : r.F.supports w) : r.right.w (r.tr'.f.obj (r.line w)) = w :=
  (congrArg PIT.Entry.width (r.slider.tag (r.line w))).symm.trans (r.hits h)

variable (h : r.F.White w)

@[instance_reducible]
def srcEye (h : r.F.White w) : r.left.all.Eye :=
  ⟨_,r.tr.rank (r.F.pack w),by rw [r.hits h.supports]; exact ⟨h,trivial⟩⟩

@[instance_reducible]
def tgtEye (h : r.F.White w) : r.right.all.Eye :=
  ⟨_,r.tr'.rank (r.F.pack w),by
    rw [r.hits' h.supports]
    exact ⟨r.F.plain_live _ r.aug.face r.aug.slots _ _ h,trivial⟩⟩

omit [DayLaw] in
lemma srcW : (r.srcEye h).w = w := r.hits h.supports

lemma tgtW : (r.tgtEye h).w = w := r.hits' h.supports

end Crossing

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
