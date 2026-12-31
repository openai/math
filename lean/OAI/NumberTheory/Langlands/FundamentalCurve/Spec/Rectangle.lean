module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Slots
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Enrich
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FrameRoute
public import OAI.NumberTheory.Langlands.ED.Diagram.PostIso.Post
import OAI.NumberTheory.Langlands.ED.Ext
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Lifting rectangle summands

Transport of a single rectangle summand (in the color label), characterized
independently at a source where no joint meter need exist.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith MeasureTheory Filter Set
open scoped Ac

variable [Division] {d : Type} [Fintype d] {R S T : Arith}



section

variable {A : Diagram d R.B} {B : Diagram d S.B} {C : Diagram d T.B}
  {F : AF R.B S.B} {G : AF S.B T.B}

/-- Pairs of base endomorphisms transport under some diagram post-iso. -/
def Carries (F : AF R.B S.B) (A : Diagram d R.B) (B : Diagram d S.B)
    (x : Mor (A 0) (A 0)) (y : Mor (B 0) (B 0)) : Prop :=
  ∃ i : Diagram.PostIso F A B, F.map x ≫ₐ (i.iso 0).hom = (i.iso 0).hom ≫ₐ y

variable {x : Mor (A 0) (A 0)} {y : Mor (B 0) (B 0)} {z : Mor (C 0) (C 0)}

theorem Carries.seq (h : Carries F A B x y) (k : Carries G B C y z) :
    Carries (F.seq G) A C x z := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  let e W := (G.iso (i.iso W)).trans (j.iso W)
  have sq {W V} {a : Mor (A W) (A V)} {b : Mor (B W) (B V)} {c : Mor (C W) (C V)}
      (h : F.map a ≫ₐ (i.iso V).hom = (i.iso W).hom ≫ₐ b)
      (k : G.map b ≫ₐ (j.iso V).hom = (j.iso W).hom ≫ₐ c) :
      (F.seq G).map a ≫ₐ (e V).hom = (e W).hom ≫ₐ c := by
    change G.map (F.map a) ≫ₐ G.map _ ≫ₐ _ = _
    rw [← Mor.seq_assoc, ← AF.map_seq, h, AF.map_seq, Mor.seq_assoc, k, ← Mor.seq_assoc]
    rfl
  exact ⟨⟨e,fun f => sq (i.nat f) (j.nat f)⟩, sq hi hj⟩

theorem Carries.idem (h : Carries F A B x y) (hy : y ≫ₐ y = y) (hf : F.Faithful) :
    x ≫ₐ x = x := by
  obtain ⟨i,hi⟩ := h
  apply hf
  apply (i.iso 0).hom_isIso.cancel_right.mp
  rw [AF.map_seq, Mor.seq_assoc, hi, ← Mor.seq_assoc, hi, Mor.seq_assoc, hy]

theorem Carries.slice (a : A.Summand) (b : B.Summand)
    (h : Carries F A B (a.proj 0) (b.proj 0))
    (hd : B.Determined) :
    (a.obj.post F).IsoOn b.obj univ := by
  obtain ⟨i,hi⟩ := h
  let f W := (i.iso W).inv ≫ₐ F.map (a.proj W) ≫ₐ (i.iso W).hom
  have sq W : (i.iso W).hom ≫ₐ f W = F.map (a.proj W) ≫ₐ (i.iso W).hom := by
    unfold f; rw [← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]
  have he : f = b.proj := by
    apply hd _ b.nat_proj
    · exact (i.iso 0).hom_isIso.cancel_left.mp ((sq _).trans hi)
    · intro W V _ _ g
      apply (i.iso W).hom_isIso.cancel_left.mp
      rw [← Mor.seq_assoc, ← i.nat, Mor.seq_assoc, sq,
        ← Mor.seq_assoc, ← AF.map_seq, a.nat_proj.univ, AF.map_seq, Mor.seq_assoc,
        i.nat, ← Mor.seq_assoc, ← sq, Mor.seq_assoc]
  rw [he] at sq
  refine Diagram.PostIso.isoOn ⟨fun W => (i.iso W).retractIso
    (show F.map (a.i W) ≫ₐ F.map (a.p W) = aid _ by rw [← AF.map_seq, a.id, AF.map_aid])
    (b.id W) (by rw [← AF.map_seq]; exact (sq _).symm), ?_⟩
  intro W V g
  change F.map (a.obj.map g) ≫ₐ F.map (a.i V) ≫ₐ (i.iso V).hom ≫ₐ b.p V =
    (F.map (a.i W) ≫ₐ (i.iso W).hom ≫ₐ b.p W) ≫ₐ b.obj.map g
  rw [← Mor.seq_assoc, ← AF.map_seq, a.nat_i.univ, AF.map_seq, Mor.seq_assoc,
    ← Mor.seq_assoc (F.map (A.map g)), i.nat]
  simp only [Mor.seq_assoc, b.nat_p.univ]

end

variable {Y : Type} [MeasurableSpace Y] {E : Set Y}

section

variable {P : R.B} {Q : S.B} {F F' : FramedList P d Y}

/-- Formal rectangle coefficient: first axis a label event,
second axis an endomorphism on the spectator. -/
def rectangle (F : FramedList P d Y) (E : Set Y) (x : Mor P P) :
    Mor (F.full 0) (F.full 0) :=
  project F.m E ≫ₐ (aid _ ⊗ₐ x)

theorem integral_post (m : TMap R S) (hm : m.PreservesRank) (i : IsoA (m.bundleAF P) Q)
    (h : Integral F.m) : Integral (F.post m hm i).m :=
  (h.post _ hm).iso _

theorem carries_post (m : TMap R S) (hm : m.PreservesRank) (i : IsoA (m.bundleAF P) Q)
    {x : Mor P P} {y : Mor Q Q}
    (k : m.bundleAF.map x ≫ₐ i.hom = i.hom ≫ₐ y) (h : Integral F.m) (he : MeasurableSet E) :
    Carries m.bundleAF F.full (F.post m hm i).full
      (rectangle F E x) (rectangle (F.post m hm i) E y) := by
  refine ⟨posted m hm F i, ?_⟩
  let j := postPairIso m (.refl (m.bundleAF (F.A 0))) i
  have hp : m.bundleAF.map (project F.m E) ≫ₐ j.hom =
      j.hom ≫ₐ project (F.post m hm i).m E := by
    change _ = j.hom ≫ₐ project ((postLabel m.toAddMap hm F.m).iso j) E
    rw [(h.post _ hm).project_iso j he, h.project_post _ hm he,
      ← Mor.seq_assoc, j.hom_inv, Mor.aid_seq]
  have hx : m.bundleAF.map (aid (F.A 0) ⊗ₐ x) ≫ₐ j.hom =
      j.hom ≫ₐ aid _ ⊗ₐ y := by
    unfold j postPairIso
    change m.bundleT.map _ ≫ₐ _ = _
    calc
      _ = (m.bundleT.mul _ _).inv ≫ₐ aid _ ⊗ₐ (m.bundleT.map x ≫ₐ i.hom) := by
        strings [m.bundleT]
      _ = _ := by
        change m.bundleT.map x ≫ₐ _ = _ at k
        rw [k]
        strings [m.bundleT]
  change _ ≫ₐ j.hom = j.hom ≫ₐ _
  rw [rectangle, rectangle, AF.map_seq, Mor.seq_assoc, hx, ← Mor.seq_assoc, hp, Mor.seq_assoc]
  rfl

theorem carries_iso (k : F.IsIso F') (h : Integral F.m) (he : MeasurableSet E) (x : Mor P P) :
    Carries (AF.id R.B) F.full F'.full (rectangle F E x) (rectangle F' E x) := by
  obtain ⟨i,hi,eq⟩ := k
  let j W := (i W).tensor (.refl P)
  let p : Diagram.PostIso (AF.id R.B) F.full F'.full := ⟨j, by
    intro W V a
    change (F.A.map a ⊗ₐ aid P) ≫ₐ ((i V).hom ⊗ₐ aid P) =
      ((i W).hom ⊗ₐ aid P) ≫ₐ (F'.A.map a ⊗ₐ aid P)
    rw [tMap_seq_tMap, tMap_seq_tMap, hi trivial trivial a]⟩
  refine ⟨p, ?_⟩
  have hp : project F.m E ≫ₐ (j 0).hom = (j 0).hom ≫ₐ project F'.m E := by
    rw [← eq, h.project_iso _ he, ← Mor.seq_assoc, (j 0).hom_inv, Mor.aid_seq]
  have hx : (aid _ ⊗ₐ x) ≫ₐ (j 0).hom = (j 0).hom ≫ₐ (aid _ ⊗ₐ x) := by unfold j; strings
  change rectangle F E x ≫ₐ (j 0).hom = (j 0).hom ≫ₐ _
  rw [rectangle, rectangle, Mor.seq_assoc, hx, ← Mor.seq_assoc, hp, Mor.seq_assoc]

theorem rectangle_summand (hf : F.full.Paints F.m) (hd : F.full.Determined)
    (he : MeasurableSet E) {x : Mor P P}
    (h : rectangle F E x ≫ₐ rectangle F E x = rectangle F E x) :
    ∃ a : F.full.Summand, a.proj 0 = rectangle F E x := by
  let p (W) := F.full.proj F.m E W ≫ₐ aid _ ⊗ₐ x
  have hp : F.full.Natural F.full univ p := by
    apply Diagram.Natural.seq (Diagram.nat_proj _ _)
    intro W V _ _ a
    change F.A.map a ⊗ₐ aid _ ≫ₐ _ = _ ≫ₐ F.A.map a ⊗ₐ aid _
    strings!
  have eq : rectangle F E x = p 0 := by rw [rectangle, project_zero hf he]
  rw [eq] at h
  obtain ⟨a,ha⟩ := Diagram.exists_summand hp (fun W => congrFun (hd (hp.seq hp) hp h) W)
  exact ⟨a, (congrFun ha _).trans eq.symm⟩

variable [R.Full] [StandardBorelSpace Y] {s : Scalar R}
  {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
  [Group X] [MeasurableMul₂ X] [MeasurableInv X]
  {U : Set X} {r : Label (P ⊗ₒ P) X} {u : Label P X}

theorem Setting.rectangle_eq [PencilExtension.{0}]
    (K : Setting s r u) (h : F.Valid s r) (he : MeasurableSet E) (hu : MeasurableSet U) :
    rectangle F E (project u U) = (F.full.part (F.color u) (E ×ˢ U)).proj 0 := by
  change _ = F.full.proj _ _ _
  rw [← project_zero (K.paints h) (he.prod hu), FramedList.color, enrichRaw,
    (integral_proj h.paints).project_prod (K.integral.lcyl _) (K.joint h) he hu,
    K.integral.project_lcyl _ hu]
  rfl

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
