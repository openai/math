module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FramePair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Probe
import OAI.NumberTheory.Langlands.CocycleCalculus
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.ED.Diagram.Generate
import OAI.NumberTheory.Langlands.ED.Pairing
import OAI.NumberTheory.Langlands.ED.Ext
import OAI.NumberTheory.Langlands.ED.Diagram.PostIso

/-!
# Painting unary labels after splitting the cocycle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith MeasureTheory
open scoped Ac

attribute [local instance] rankCC

variable {R : Arith} {P : R.B}
  {G : Type} [MeasurableSpace G] [Group G] [MeasurableMul₂ G] [MeasurableInv G]
  {u : Label P G}

theorem Integral.edge24_split [R.Full] [StandardBorelSpace G]
    (h : Integral u) (A B : R.B) :
    edge24 u.edge A B = (u.lcyl A).cross (u.lcyl B) := by
  have hl : edge24 (u.cyl P) A B = (u.lcyl A).cyl _ := by
    apply ((h.cyl _).edge _ _).ext ((h.lcyl _).cyl _)
    intro E he
    rw [(h.cyl _).project_edge _ _ he, h.project_cyl _ he,
      (h.lcyl _).project_cyl _ he, h.project_lcyl _ he]
    unfold act24 tInterchange
    strings

  have hr : edge24 (u.lcyl P) A B = (u.lcyl B).lcyl _ := by
    apply ((h.lcyl _).edge _ _).ext ((h.lcyl _).lcyl _)
    intro E he
    rw [(h.lcyl _).project_edge _ _ he, h.project_lcyl _ he,
      (h.lcyl _).project_lcyl _ he, h.project_lcyl _ he]
    unfold act24 tInterchange
    strings
  apply Meter.HasMul.unique _ (Meter.hasMul_cross ..)
  rw [← hl, ← hr]
  unfold edge24 Meter.iso Meter.lcyl
  rw [← Meter.push_inv, ← Meter.push_inv]
  exact ((Meter.hasMul_cross u u).push _).push _

variable [Division] {s : Scalar R}
  {d d' Y Y' : Type} [Fintype d] [Fintype d']
  [MeasurableSpace Y] [MeasurableSpace Y']
  {r : Label (P ⊗ₒ P) G} {F : FramedList P d Y} {F' : FramedList P d' Y'}

/-- Full label after splitting. -/
abbrev FramedList.color (F : FramedList P d Y) (u : Label P G) :=
  enrichRaw F.m u

structure Setting (s : Scalar R) (r : Label (P ⊗ₒ P) G) (u : Label P G) : Prop where
  valid : s.Valid
  edge : Edge r
  clear : Clear u
  split : r = u.edge

namespace Setting

variable [R.Full] (K : Setting s r u) (h : F.Valid s r) (h' : F'.Valid s r)
include K

theorem thread (h : F.Valid s r) (h' : F'.Valid s r) : Thread s r F F' :=
  ⟨K.valid,K.edge.weak,h,h'⟩

include h in
theorem full : s.Horizontal F.full := h.full K.valid K.edge.weak

omit [R.Full] [Division] in
theorem integral : Integral u := K.clear.integral K.edge.neutral

variable [StandardBorelSpace G]

omit [Division] in
theorem edge24_eq (A B : R.B) :
    edge24 r A B = (u.lcyl A).cross (u.lcyl B) := by
  rw [K.split, K.integral.edge24_split]

variable [StandardBorelSpace Y] [StandardBorelSpace Y']

include h

theorem joint : F.m.Joint (u.lcyl _) := by
  have c := EdgeComm.left h.comm (integral_proj h.paints) K.edge.weak.integral (F.A 0)
  rw [K.edge24_eq] at c
  apply Meter.Commute.joint
  refine (Meter.commute_cyl_cross_iff ?_).mp c
  simp
  exact mul_pos h.horizontal.pos K.edge.weak.pos

theorem read_left : (F.color u).Read F.m Prod.fst := (K.joint h).left

theorem read_right : (F.color u).Read (u.lcyl _) Prod.snd := (K.joint h).right

theorem law_left : F.m.law = (F.color u).law.map Prod.fst :=
  (K.read_left h).law_eq


omit [R.Full] [StandardBorelSpace Y] [StandardBorelSpace G] h in
theorem projects_u {E} (he : MeasurableSet E) :
    F.full.Projects (u.lcyl _) E (fun _ => aid _ ⊗ₐ project u E) := by
  have p := (K.integral.isProject he).lcyl (F.A 0)
  refine ⟨?_, ?_, p.range, p.ker⟩
  · intro W V _ _ a
    change F.A.map a ⊗ₐ aid P ≫ₐ _ = _ ≫ₐ F.A.map a ⊗ₐ aid P
    strings!
  · intro W
    rw [tMap_seq_tMap, (K.integral.isProject he).idem]; simp

theorem paints [PencilExtension.{0}] : F.full.Paints (F.color u) :=
  h.paints.prod ((K.full h).determined K.valid) (fun _ he => ⟨_, K.projects_u he⟩) (K.joint h)

include h'

theorem read_rel : ((F.color u).pair (F'.color u)).Read (F.weave F' r) rel := by
  have j := Meter.joint_cyl_lcyl (F.color u) (F'.color u)
  unfold FramedList.weave weaveRaw
  rw [K.edge24_eq]
  exact ((j.left.trans ((K.read_left h).push _)).prod
    (j.right.trans ((K.read_left h').push _))).prod
    ((j.left.trans ((K.read_right h).push _)).mul
      (j.right.trans ((K.read_right h').push _)).inv)


theorem law_rel :
    (F.weave F' r).law = ((F.color u).law.prod (F'.color u).law).map rel := by
  rw [(K.read_rel h h').law_eq, Meter.law_pair]

variable [PencilExtension.{0}] [Division.Laws]

theorem price_rel (x y) {E} (he : MeasurableSet E) :
    F.crossPrice s F' r x y E =
    pairPrice s F.full F'.full ((F.color u).pair (F'.color u)) x y (rel ⁻¹' E) := by
  have k := K.full h
  have k' := K.full h'
  have b := k.product_cross K.valid k'
  have hx := (k.cross K.valid k').family K.valid
  have t := K.read_rel h h'
  have p := paint_pair b.splitting hx (K.paints h) (K.paints h')
  unfold FramedList.crossPrice pairPrice
  dsimp only
  rw [dite_eq_left b, dite_eq_left b, ← t.2, Meter.iso, Meter.push_map]
  exact p.price_map t.1 he hx x y


end Setting

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

