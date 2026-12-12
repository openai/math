module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.ClosedCube
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.PairSpec
public import OAI.NumberTheory.Transcendence.Geo.Point.SupportInf
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! The intersection cube of a family of closed subschemes. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cube.IsClosedCube

variable {ι : Type}

section

variable {S : Scheme.{0}} {X : Cube ι ⥤ SFT S}
  {D : ι → (X.obj empty).X.IdealSheafData}
  (h : IsClosedCube X D)
include h

lemma projective (hp : IsProjective (X.obj empty).π)
    (a : Cube ι) : IsProjective (X.obj a).π := by
  have := h.closed (stop a)
  rw [← (X.map (stop a)).over]
  exact IsProjective.comp_isClosedImmersion ..

lemma smooth (hs : (X.obj empty).π.SNC D) (a : Cube ι) :
    Smooth (X.obj a).π := by
  have := h.closed (stop a)
  have hj : (X.obj empty).π.SmoothIdeal (X.map (stop a)).hom.ker := by
    rw [h.ker_stop]
    exact hs.smoothIdeal _
  rw [← (X.map (stop a)).over]
  exact (Scheme.Hom.smoothIdeal_ker_iff.mp hj).1

lemma factors : Factors X ((X.obj empty).closedImm (iInf D)) := by
  intro i
  have hj : iInf D ≤ (X.map (stop (one i))).hom.ker := by rw [h.ker_axis]; exact iInf_le D i
  exact ⟨_, SFT.Hom.closedLift_imm _ _ hj⟩

lemma range_closedImm [Finite ι] :
    Set.range ((X.obj empty).closedImm (iInf D)).hom =
      ⋃ i, Set.range (X.map (stop (one i))).hom := by
  rw [SFT.closedImm_hom, Scheme.IdealSheafData.range_subschemeι]
  simp only [h.range_axis]
  ext x
  exact (Scheme.IdealSheafData.mem_support_iInf D x).trans Set.mem_iUnion.symm

end

variable [LinearOrder ι] [Fintype ι] {k : Type} [Field k]

lemma qiso [BettiPair] {X : Cube ι ⥤ SchFT k}
    {D : ι → (X.obj empty).X.IdealSheafData} (h : IsClosedCube X D)
    (s : (Sp k).pt ℂ) (A : Type) [AddCommGroup A] :
    (Cell.pull (Betti.via (SFT.anFunctor s) A) (toPair X _ h.factors)).Qiso :=
  BettiPair.qiso s X _ h.factors h.cartesian inferInstance h.axis h.range_closedImm.le A

private def Resolved (B : Cell (SchFT k)) : Prop :=
  ∃ (C : Cell (SchFT k)) (f : C ⟶ B),
    (∀ j, Smooth (C.X j).π ∧ IsProjective (C.X j).π) ∧
    ∀ s A [AddCommGroup A], (Cell.pull (Betti.via (SFT.anFunctor s) A) f).Qiso

private def ResolvedAt (X : SchFT k) (D : ι → X.X.IdealSheafData) : Prop :=
  X.π.SNC D → IsProjective X.π → Resolved (Cell.pair (X.closedImm (iInf D)))

private lemma resolve' [BettiPair] {Y : Cube ι ⥤ SchFT k}
    {D : ι → (Y.obj empty).X.IdealSheafData} (h : IsClosedCube Y D) :
    ResolvedAt (Y.obj empty) D := fun hs hp =>
  ⟨_, toPair Y _ h.factors, fun j => ⟨h.smooth hs j, h.projective hp j⟩, h.qiso⟩

lemma resolve [BettiPair] (X : SchFT k) (D : ι → X.X.IdealSheafData)
    (hs : X.π.SNC D) (hp : IsProjective X.π) :
    ∃ (C : Cell (SchFT k)) (f : C ⟶ Cell.pair (X.closedImm (iInf D))),
      (∀ j, Smooth (C.X j).π ∧ IsProjective (C.X j).π) ∧
      ∀ s A [AddCommGroup A], (Cell.pull (Betti.via (SFT.anFunctor s) A) f).Qiso := by
  have h : ResolvedAt X D := resolve' (X.isClosedCube D)
  exact h hs hp

end OAI.NumberTheory.Transcendence.Cube.IsClosedCube
