module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Integral
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.AcProjectors
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.ED.Ext
import OAI.NumberTheory.Langlands.ED.Diagram.Proj
import OAI.NumberTheory.Langlands.ED.Pairing
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AmplificationAndReversal

/-!
# The commutation test for frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith
open scoped Ac

variable {R : Arith} {Y G : Type} [MeasurableSpace Y] [MeasurableSpace G]
  {X P : R.B}


theorem Clear.integral {m : Label P Y} (h : Clear m) (hp : Bundle.Neutral P) :
    Integral m := by
  intro E hE
  let A := hp.inN
  obtain ⟨U,hu⟩ := (R.exists_sub_nGen_iff A _).mpr (h _ hE)
  obtain ⟨V,hv⟩ := (R.exists_sub_nGen_iff A _).mpr (h _ hE.compl)
  have hc := m.cell_isCompl hE
  have hc' : IsCompl U V := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor <;> apply (R.isometry_sub_nGen A).injective
    · rw [R.exact_nGen.sub_inf, hu, hv, R.nGen.sub_bot]
      exact hc.inf_eq_bot
    · rw [R.exact_nGen.sub_sup, hu, hv, R.nGen.sub_top]
      exact hc.sup_eq_top
  obtain ⟨p,hi,hr,hk⟩ := Sb.exists_projector hc'
  refine ⟨p, hi, ?_, ?_⟩
  · change (R.nGen.map p).range = _
    rw [← R.exact_nGen.sub_range, hr]
    exact hu
  · change (R.nGen.map p).ker = _
    rw [← R.exact_nGen.sub_ker, hk]
    exact hv

structure WeakEdge [Group G] [MeasurableMul₂ G] (r : Label (P ⊗ₒ P) G) : Prop where
  cocycle : (wires R).IsCocycle P r
  integral : Integral r

theorem Edge.weak [R.Full] [Group G] [MeasurableMul₂ G] {r : Label (P ⊗ₒ P) G}
    (h : Edge r) : WeakEdge r :=
  ⟨h.cocycle, h.clear.integral (h.neutral.tensor h.neutral)⟩

theorem WeakEdge.pos [Group G] [MeasurableMul₂ G] {r : Label (P ⊗ₒ P) G}
    (h : WeakEdge r) :
    0 < brank P := by
  have hh := h.cocycle.pos
  simp at hh
  exact hh



section

variable {C : Ac} [Tensor C] {X P : C}

/-- A commutation equation on a triple. -/
def LeftSq (f : Mor (X ⊗ₒ P) (X ⊗ₒ P)) (g : Mor (P ⊗ₒ P) (P ⊗ₒ P)) : Prop :=
  let p := (tAssoc ..).inv ≫ₐ f ⊗ₐ aid P ≫ₐ (tAssoc ..).hom
  let q := aid X ⊗ₐ g
  p ≫ₐ q = q ≫ₐ p

def RightSq (f : Mor (X ⊗ₒ P) (X ⊗ₒ P)) (g : Mor (P ⊗ₒ P) (P ⊗ₒ P)) : Prop :=
  let p := aid P ⊗ₐ f
  let i := (tAssoc P X P).symm.trans (((tBraid ..).tensor (.refl P)).trans (tAssoc ..))
  let q := i.hom ≫ₐ aid X ⊗ₐ g ≫ₐ i.inv
  p ≫ₐ q = q ≫ₐ p

theorem rightSq_iff (f : Mor (X ⊗ₒ P) (X ⊗ₒ P)) (g : Mor (P ⊗ₒ P) (P ⊗ₒ P)) :
    RightSq f g ↔ LeftSq f ((tBraid ..).inv ≫ₐ g ≫ₐ (tBraid ..).hom) := by
  let i := (tBraid P (X ⊗ₒ P)).trans (tAssoc ..)
  constructor <;> intro h
  · exact Eq.trans (by unfold i; strings)
      ((congrArg (fun x => i.inv ≫ₐ x ≫ₐ i.hom) h).trans (by unfold i; strings))
  · exact Eq.trans (by unfold i; strings)
      ((congrArg (fun x => i.hom ≫ₐ x ≫ₐ i.inv) h).trans (by unfold i; strings))

end


theorem Integral.edgeComm_iff {m : Label (X ⊗ₒ P) Y} {r : Label (P ⊗ₒ P) G}
    (h : Integral m) (k : Integral r) :
    EdgeComm m r ↔ ∀ A E, MeasurableSet A → MeasurableSet E →
      LeftSq (project m A) (project r E) := by
  rw [EdgeComm, Meter.cyl12_eq,
    ((h.cyl _).iso _).commute_iff (k.lcyl _)]
  refine forall_congr' fun A => forall_congr' fun E => forall_congr' fun ha =>
    forall_congr' fun he => ?_
  rw [(h.cyl _).project_iso _ ha, h.project_cyl _ ha, k.project_lcyl _ he]
  rfl

section

theorem WeakEdge.right_iff [Group G] [MeasurableMul₂ G] [MeasurableInv G]
    {r : Label (P ⊗ₒ P) G} (hr : WeakEdge r) (f : Mor (X ⊗ₒ P) (X ⊗ₒ P))
    {E} (he : MeasurableSet E) :
    RightSq f (project r E) ↔ LeftSq f (project r ((·⁻¹) ⁻¹' E)) := by
  rw [rightSq_iff, ← hr.integral.project_iso _ he, hr.cocycle.reversal]
  exact iff_of_eq (congrArg _ (hr.integral.project_map _ measurable_inv he))

variable [Division] {d : Type} [Fintype d]

section

variable {A : Diagram d R.B} {y : Label (A 0) Y}

theorem isProject_proj (h : A.Paints y) {E} (hE : MeasurableSet E) :
    IsProject y E (A.proj y E 0) := by
  have k := h.projects hE
  exact ⟨k.idem _, k.range, k.ker⟩

theorem integral_proj (h : A.Paints y) : Integral y :=
  fun _ he => ⟨_, isProject_proj h he⟩

theorem project_zero (h : A.Paints y) {E} (hE : MeasurableSet E) :
    project y E = A.proj y E 0 :=
  (isProject_proj h hE).eq

end

variable [Group G] [MeasurableMul₂ G] {s : Scalar R}
  {r : Label (P ⊗ₒ P) G} {F : FramedList P d Y}


theorem FramedList.Valid.full (h : F.Valid s r) (hs : s.Valid) (hr : WeakEdge r) :
    s.Horizontal F.full :=
  h.horizontal.spect hs hr.pos

theorem comm_iff_left (hr : WeakEdge r) (hp : F.full.Paints F.m) :
    F.Comm r ↔ LeftComm r F 0 := by
  rw [FramedList.Comm, (integral_proj hp).edgeComm_iff hr.integral]
  refine forall_congr' fun A => forall_congr' fun E => forall_congr' fun ha =>
    forall_congr' fun he => ?_
  rw [project_zero hp ha]
  rfl

theorem leftComm_iff_right [MeasurableInv G] (hr : WeakEdge r) (W) :
    LeftComm r F W ↔ RightComm r F W := by
  constructor
  · intro h A E ha he
    exact (hr.right_iff _ he).mpr (h _ _ ha (measurable_inv he))
  · intro h A E ha he
    have he' := measurable_inv he
    convert (hr.right_iff _ he').mp (h _ _ ha he') using 1

    rw [show (fun x => x⁻¹) ⁻¹' Inv.inv ⁻¹' E = E by ext; simp]
    rfl

theorem FramedList.Valid.leftComm [PencilExtension.{0}] (h : F.Valid s r)
    (hs : s.Valid) (hr : WeakEdge r) (W) : LeftComm r F W := by
  intro A E ha he
  let X := F.A.post (tRight (P ⊗ₒ P))
  let Y := F.full.post (tRight P)
  have pos : 0 < brank (P ⊗ₒ P) := by
    rw [brank_tensor]
    exact mul_pos hr.pos hr.pos
  have hd := (h.horizontal.spect hs pos).determined hs
  have h₁ : X.Natural Y Set.univ (fun W => (tAssoc (F.A W) P P).inv) := by
    intro W V _ _ a
    change (F.A.map a) ⊗ₐ aid _ ≫ₐ _ = _ ≫ₐ ((F.A.map a) ⊗ₐ aid _) ⊗ₐ aid _
    strings
  have h₂ : Y.Natural X Set.univ (fun W => (tAssoc (F.A W) P P).hom) := by
    intro W V _ _ a
    change ((F.A.map a) ⊗ₐ aid _) ⊗ₐ aid _ ≫ₐ _ = _ ≫ₐ (F.A.map a) ⊗ₐ aid _
    strings
  have hp := h₁.seq (((h.paints.projects ha).nat.post (tRight P)).seq h₂)
  have hq : X.Natural X Set.univ (fun W => aid (F.A W) ⊗ₐ project r E) := by
    intro W V _ _ a
    change (F.A.map a) ⊗ₐ aid _ ≫ₐ _ = _ ≫ₐ (F.A.map a) ⊗ₐ aid _
    strings
  exact congrFun (hd (hp.seq hq) (hq.seq hp) ((comm_iff_left hr h.paints).mp h.comm A E ha he)) W

end


section

variable {C : Ac} [Tensor C] {X P : C}
  {f : Mor (X ⊗ₒ P) (X ⊗ₒ P)} {g : Mor (P ⊗ₒ P) (P ⊗ₒ P)}

theorem LeftSq.act24_left (h : LeftSq f g) (Y : C) :
    f ⊗ₐ aid _ ≫ₐ act24 g X Y = act24 g X Y ≫ₐ f ⊗ₐ aid _ := by
  let i := (tInterchange X P Y P).trans <|
    ((tBraid ..).tensor (.refl _)).trans (tAssoc ..)
  unfold act24
  have eq := congrArg (fun a => i.hom ≫ₐ aid Y ⊗ₐ a ≫ₐ i.inv) h
  unfold i tInterchange at *
  exact Eq.trans (by strings) (eq.trans (by strings))

theorem RightSq.act24_right (h : RightSq f g) (Y : C) :
    aid _ ⊗ₐ f ≫ₐ act24 g Y X = act24 g Y X ≫ₐ aid _ ⊗ₐ f := by
  unfold act24 tInterchange
  have eq := congrArg (fun a => (tAssoc ..).hom ≫ₐ aid Y ⊗ₐ a ≫ₐ (tAssoc ..).inv) h
  exact Eq.trans (by strings) (eq.trans (by strings))

end


variable {r : Label (P ⊗ₒ P) G} {m : Label (X ⊗ₒ P) Y}

theorem Integral.edge (h : Integral r) (A B : R.B) : Integral (edge24 r A B) :=
  (h.lcyl _).iso _

theorem Integral.project_edge (h : Integral r) (A B : R.B) {E} (he : MeasurableSet E) :
    project (edge24 r A B) E = act24 (project r E) A B := by
  rw [edge24, (h.lcyl _).project_iso _ he, h.project_lcyl _ he]
  rfl

theorem EdgeComm.left (c : EdgeComm m r) (h : Integral m) (k : Integral r) (Y : R.B) :
    (m.cyl (Y ⊗ₒ P)).Commute (edge24 r X Y) := by
  rw [(h.cyl _).commute_iff (k.edge _ _)]
  intro A E ha he
  rw [h.project_cyl _ ha, k.project_edge _ _ he]
  exact ((h.edgeComm_iff k).mp c _ _ ha he).act24_left Y

theorem EdgeComm.right [Group G] [MeasurableMul₂ G] [MeasurableInv G]
    (c : EdgeComm m r) (h : Integral m) (hr : WeakEdge r) (Y : R.B) :
    (m.lcyl (Y ⊗ₒ P)).Commute (edge24 r Y X) := by
  have k := hr.integral
  rw [(h.lcyl _).commute_iff (k.edge _ _)]
  intro A E ha he
  rw [h.project_lcyl _ ha, k.project_edge _ _ he]
  apply RightSq.act24_right

  rw [hr.right_iff _ he]
  exact (h.edgeComm_iff k).mp c _ _ ha (measurable_inv he)

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

