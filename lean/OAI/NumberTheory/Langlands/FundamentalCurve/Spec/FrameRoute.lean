module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FramePair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.ConduitTrace
import OAI.NumberTheory.Langlands.ED.Pairing
import OAI.NumberTheory.Langlands.ED.Ext
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.CocycleCalculus
import OAI.NumberTheory.Langlands.ED.Diagram.Proj

/-!
# Sending the framed labels along arithmetic extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith
open scoped Ac

variable {R S : Arith} (m : TMap R S) (hm : m.PreservesRank)

def postTrace : Trace R.G S.G where
  path := m.gT
  scales := AF.scales_one_iff.mpr ⟨m.exactG, hm⟩


abbrev postRoute : Conduit (wires R) (wires S) :=
  (postTrace m hm).route.target

variable {X X' P : R.B} {Z Z' Q : S.B}
  {Y Y' G : Type} [MeasurableSpace Y] [MeasurableSpace Y'] [MeasurableSpace G]

def postPlan (i : IsoA (m.bundleAF X) Z) : (postRoute m hm).plan X Z :=
  S.gen.iso i

theorem pair_plan (i : IsoA (m.bundleAF X) Z) (j : IsoA (m.bundleAF X') Z') :
    (postRoute m hm).pair (postPlan m hm i) (postPlan m hm j) =
      postPlan m hm (postPairIso m i j) := by
  have e : S.gen.iso (m.bundleT.mul X X').symm =
      (m.gT.mul (R.gen X) (R.gen X')).symm :=
    IsoA.ext (m.mul_inv X X')
  symm
  unfold postPlan postPairIso
  rw [gen_trans, gen_tensor_iso, e]
  rfl

theorem send_plan (i : IsoA (m.bundleAF X) Z) (y : Label X Y) :
    (postRoute m hm).send (postPlan m hm i) y =
      (postLabel m.toAddMap hm y).iso i :=
  Meter.ext (fun _ _ => rfl)

theorem send_pair (i : IsoA (m.bundleAF X) Z) (j : IsoA (m.bundleAF X') Z')
    (y : Label (X ⊗ₒ X') Y) :
    (postRoute m hm).send ((postRoute m hm).pair (postPlan m hm i) (postPlan m hm j)) y =
      postPair m hm i j y := by
  rw [pair_plan, send_plan]; rfl


attribute [local instance] rankCC

theorem WeakEdge.post [R.Full] [Group G] [MeasurableMul₂ G] [StandardBorelSpace G]
    {r : Label (P ⊗ₒ P) G} (h : WeakEdge r) (i : IsoA (m.bundleAF P) Q) :
    WeakEdge (postPair m hm i i r) := by
  constructor
  · rw [← send_pair, Conduit.cocycle]
    exact h.cocycle
  · exact (h.integral.post _ _).iso _

theorem EdgeComm.post {r : Label (P ⊗ₒ P) G} {y : Label (X ⊗ₒ P) Y}
    (h : EdgeComm y r) (j : IsoA (m.bundleAF X) Z) (i : IsoA (m.bundleAF P) Q) :
    EdgeComm (postPair m hm j i y) (postPair m hm i i r) := by
  rw [← send_pair, ← send_pair m hm i i, Conduit.edgeComm]
  exact h

theorem postPair_law (i : IsoA (m.bundleAF X) Z) (j : IsoA (m.bundleAF X') Z')
    (y : Label (X ⊗ₒ X') Y) :
    (postPair m hm i j y).law = y.law := by
  rw [← send_pair, Conduit.send_law]

variable [Division] {d d' : Type} [Fintype d] [Fintype d']

def posted (F : FramedList P d Y) (i : IsoA (m.bundleAF P) Q) :
    Diagram.PostIso m.bundleAF F.full (F.post m hm i).full where
  iso w := postPairIso m (.refl _) i
  nat {w v} f := by

    change m.bundleT.map (F.A.map f ⊗ₐ aid P) ≫ₐ _ =
      _ ≫ₐ m.bundleT.map (F.A.map f) ⊗ₐ aid Q
    unfold postPairIso
    strings [m.bundleT]

theorem Thread.post_weave [R.Full] [StandardBorelSpace Y] [StandardBorelSpace Y']
    [Group G] [MeasurableMul₂ G] [MeasurableInv G] [StandardBorelSpace G]
    {s : Scalar R} {r : Label (P ⊗ₒ P) G} {F : FramedList P d Y} {F' : FramedList P d' Y'}
    (h : Thread s r F F') (i : IsoA (m.bundleAF P) Q) :
    (F.post m hm i).weave (F'.post m hm i) (postPair m hm i i r) =
      postPair m hm ((posted m hm F i).iso 0) ((posted m hm F' i).iso 0) (F.weave F' r) := by
  symm
  rw [← send_pair m hm _ _ (F.weave F' r)]
  dsimp only [posted]
  erw [← pair_plan, ← pair_plan]
  have j := Meter.joint_cyl_lcyl F.m F'.m
  refine ((postRoute m hm).send_prod _ h.joint).trans ?_
  erw [Meter.pair, Conduit.send_prod _ _ j, Conduit.send_edge24,
    Conduit.send_cyl, Conduit.send_lcyl, send_pair, send_pair, send_pair]
  rfl


variable {s : Scalar R}

omit [Division] in
theorem scalarPost_valid (h : s.Valid) : (scalarPost s m).Valid := by
  constructor
  · intro a b; unfold scalarPost; rw [h.add, TFun.mapUnit_add]
  · intro a b; unfold scalarPost; rw [h.mul, TFun.mapUnit_seq]
  · unfold scalarPost; rw [h.one, TFun.mapUnit_aid]

omit [Division] in
theorem preserves_scalarPost (s : Scalar R) :
    s.target.Preserves (scalarPost s m).target m.bundleAF where
  linear _ X := m.cT.map_tScalar _ (R.obj X)
  exact _ _ _ _ _ h := m.exactC h

include hm in
theorem horizontal_post (hs : s.Valid) {A : Diagram d R.B}
    (ha : s.Horizontal A) : (scalarPost s m).Horizontal (A.post m.bundleAF) where
  pencil := ha.pencil.post (scalarPost_valid m hs).effective (preserves_scalarPost ..)
  pos := lt_of_lt_of_eq ha.pos (hm _).symm

variable [R.Full] [PencilExtension.{0}]
  [Group G] [MeasurableMul₂ G] [StandardBorelSpace G]
  {r : Label (P ⊗ₒ P) G} (i : IsoA (m.bundleAF P) Q)


theorem FramedList.Valid.post (hs : s.Valid) (hr : WeakEdge r)
    {F : FramedList P d Y} (h : F.Valid s r) :
    (F.post m hm i).Valid (scalarPost s m) (postPair m hm i i r) := by
  have ha := horizontal_post m hm hs h.horizontal
  have hs' := scalarPost_valid m hs
  refine ⟨ha, ?_, EdgeComm.post m hm h.comm _ i⟩
  intro E he
  have k := integral_proj h.paints
  have l := k.post _ hm
  have hi : (posted m hm F i).Match F.m (F.post m hm i).m E E := by
    apply project_match _ h.paints (l.iso _) he he
    erw [l.project_iso _ he, k.project_post _ hm he]
    rfl
  exact hi.projects ((ha.spect hs' (hr.post m hm i).pos).determined hs') he

theorem Thread.post {F : FramedList P d Y} {F' : FramedList P d' Y'}
    (h : Thread s r F F') :
    Thread (scalarPost s m) (postPair m hm i i r) (F.post m hm i) (F'.post m hm i) :=
  ⟨scalarPost_valid m h.valid, h.edge.post m hm i, h.left.post m hm i h.valid h.edge,
    h.right.post m hm i h.valid h.edge⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

end
end

/-!
# Padding and isomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith
open scoped Ac

section

variable {C : Ac} [Tensor C] {X X' P : C}
  {p : Mor (X ⊗ₒ P) (X ⊗ₒ P)} {q : Mor (P ⊗ₒ P) (P ⊗ₒ P)}

theorem LeftSq.pad (h : LeftSq p q) (N : C) :
    LeftSq ((padIso X P N).inv ≫ₐ p ⊗ₐ aid N ≫ₐ (padIso ..).hom) q := by
  let i := padIso X (P ⊗ₒ P) N
  have e := congrArg (fun f => i.inv ≫ₐ f ⊗ₐ aid N ≫ₐ i.hom) h
  unfold i padIso at *
  exact Eq.trans (by strings) (e.trans (by strings))

theorem LeftSq.iso (h : LeftSq p q) (j : IsoA X X') :
    LeftSq ((j.tensor (.refl P)).inv ≫ₐ p ≫ₐ (j.tensor (.refl P)).hom) q := by
  have e := congrArg (fun f => j.inv ⊗ₐ aid _ ≫ₐ f ≫ₐ j.hom ⊗ₐ aid _) h
  exact Eq.trans (by strings) (e.trans (by strings))


def padPairIso (X X' P N : C) :
    IsoA (((X ⊗ₒ P) ⊗ₒ (X' ⊗ₒ P)) ⊗ₒ N) (((X ⊗ₒ N) ⊗ₒ P) ⊗ₒ (X' ⊗ₒ P)) :=
  (padIso ..).trans ((padIso ..).tensor (.refl _))

end

variable [Division] {d d' : Type} [Fintype d] [Fintype d']
  {R : Arith} {P : R.B} {s : Scalar R}
  {Y Y' G : Type} [MeasurableSpace Y] [MeasurableSpace Y'] [MeasurableSpace G]
  {F : FramedList P d Y} {r : Label (P ⊗ₒ P) G}

def padded (F : FramedList P d Y) (N : R.B) :
    Diagram.PostIso (tRight N) F.full (F.pad N).full where
  iso W := padIso (F.A W) P N
  nat f := by
    change (F.A.map f ⊗ₐ aid P) ⊗ₐ aid N ≫ₐ _ = _ ≫ₐ (F.A.map f ⊗ₐ aid N) ⊗ₐ aid P
    unfold padIso
    strings!

theorem FramedList.Valid.map (h : F.Valid s r) (f : Y → Y') (hf : Measurable f) :
    (F.map f hf).Valid s r := by
  refine ⟨h.horizontal, h.paints.map hf, ?_⟩
  change ((F.m.map f hf).push _).Commute _
  erw [Meter.push_map]
  exact h.comm.map_left _ _


variable [PencilExtension.{0}] [Group G] [MeasurableMul₂ G]

namespace FramedList.Valid

variable (h : F.Valid s r) (hs : s.Valid) (hr : WeakEdge r) (N : R.B) (hn : 0 < brank N)
include h hs hr

theorem iso {F' : FramedList P d Y} (e : F.IsIso F') :
    F'.Valid s r := by
  obtain ⟨j,hj,eq⟩ := e
  have ha : s.Horizontal F'.A := {
    pencil := h.horizontal.pencil.iso hs.effective (hj.isoOn (fun w _ => (j w).hom_isIso))
    pos := h.horizontal.pos.trans_eq (brank_iso (j 0)) }
  let i : Diagram.PostIso (AF.id R.B) F.full F'.full :=
    ⟨fun w => (j w).tensor (.refl P), (hj.post (tRight P)).univ⟩
  have k := integral_proj h.paints
  refine ⟨ha, ?_, ?_⟩
  · rw [← eq]
    intro E he
    have hi := project_match i h.paints (k.iso _) he he (k.project_iso _ he)
    exact hi.projects ((ha.spect hs hr.pos).determined hs) he
  · unfold Comm
    rw [← eq, (k.iso _).edgeComm_iff hr.integral]
    intro A E ha he
    rw [k.project_iso _ ha]
    exact ((k.edgeComm_iff hr.integral).mp h.comm _ _ ha he).iso _


omit [Group G] [MeasurableMul₂ G] [PencilExtension.{0}] hs hr in
theorem pad_match {E} (he : MeasurableSet E) :
    (padded F N).Match F.m (F.pad N).m E E := by
  have k := integral_proj h.paints
  apply project_match _ h.paints ((k.cyl N).iso _) he he
  erw [(k.cyl N).project_iso _ he, k.project_cyl _ he]
  rfl

include hn

theorem pad : (F.pad N).Valid s r := by
  have ha := h.horizontal.spect hs hn
  refine ⟨ha, ?_, ?_⟩
  · intro E he
    exact (h.pad_match _ he).projects ((ha.spect hs hr.pos).determined hs) he
  · have k := integral_proj h.paints
    apply (((k.cyl _).iso _).edgeComm_iff hr.integral).mpr
    intro A E ha he
    erw [(k.cyl _).project_iso _ ha, k.project_cyl _ ha]
    exact ((k.edgeComm_iff hr.integral).mp h.comm _ _ ha he).pad _

theorem proj_pad {E} (he : MeasurableSet E) (W) :
    (F.pad N).full.proj (F.pad N).m E W =
      (padIso (F.A W) P N).inv ≫ₐ F.full.proj F.m E W ⊗ₐ aid N ≫ₐ (padIso ..).hom := by
  have k := h.pad hs hr N hn
  have e := (h.pad_match N he).sq ((k.full hs hr).determined hs) k.paints he W
  change _ = ((padded F N).iso W).inv ≫ₐ
    (tRight N).map (F.full.proj F.m E W) ≫ₐ ((padded F N).iso W).hom
  rw [e]; simp

end FramedList.Valid


namespace Thread

variable {F' : FramedList P d' Y'} (h : Thread s r F F') (N : R.B)
include h

theorem pad (hn : 0 < brank N) : Thread s r (F.pad N) F' :=
  ⟨h.valid, h.edge, h.left.pad h.valid h.edge N hn, h.right⟩

omit [PencilExtension.{0}] in
theorem pad_weave [R.Full] [StandardBorelSpace Y] [StandardBorelSpace Y']
    [MeasurableInv G] [StandardBorelSpace G] :
    (F.pad N).weave F' r = ((F.weave F' r).cyl N).iso (padPairIso ..) := by
  have k := integral_proj h.left.paints
  have k' := integral_proj h.right.paints
  have kr := h.edge.integral
  let A := F.A 0
  let B := F'.A 0
  let i := padPairIso A B P N
  have h₁ : (((F.m.cyl (B ⊗ₒ P)).cyl N).iso i) =
      (F.pad N).m.cyl _ := by
    apply (((k.cyl _).cyl _).iso _).ext (((k.cyl _).iso _).cyl _)
    intro E he
    rw [((k.cyl _).cyl _).project_iso _ he, ((k.cyl _).iso _).project_cyl _ he,
      (k.cyl _).project_cyl _ he, (k.cyl _).project_iso _ he,
      k.project_cyl _ he, k.project_cyl _ he]
    unfold i padPairIso padIso
    strings!

  have h₂ : (((F'.m.lcyl (A ⊗ₒ P)).cyl N).iso i) = F'.m.lcyl _ := by
    apply (((k'.lcyl _).cyl _).iso _).ext (k'.lcyl _)
    intro E he
    rw [((k'.lcyl _).cyl _).project_iso _ he, (k'.lcyl _).project_cyl _ he,
      k'.project_lcyl _ he, k'.project_lcyl _ he]
    unfold i padPairIso padIso
    strings!
  have h₃ : ((edge24 r A B).cyl N).iso i = edge24 r _ _ := by
    apply (((kr.edge _ _).cyl _).iso _).ext (kr.edge _ _)
    intro E he
    rw [((kr.edge _ _).cyl _).project_iso _ he, (kr.edge _ _).project_cyl _ he,
      kr.project_edge _ _ he, kr.project_edge _ _ he]
    unfold i padPairIso padIso act24 tInterchange
    strings!
  have j := Meter.joint_cyl_lcyl F.m F'.m
  symm
  unfold Meter.iso Meter.cyl
  change (((F.m.pair F'.m).prod _).push _).push _ = _
  rw [h.joint.push_prod, (h.joint.push _).push_prod, Meter.pair, j.push_prod,
    (j.push _).push_prod]
  exact congrArg₂ Meter.prod (congrArg₂ Meter.prod h₁ h₂) h₃

end Thread

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
