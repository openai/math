module

public import OAI.NumberTheory.Langlands.Multiplicity
public import OAI.NumberTheory.Langlands.TimeGroupIndex
public import OAI.NumberTheory.Langlands.FRep.FrobeniusMore

/-!
# Induction of multiplicity spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped _root_.OAI.GroupTheory.Langlands


open TimeGroup Topology

variable {K : Type*} [Group K] [TopologicalSpace K]

namespace TimeGroup

open Langlands

variable {B A : OpenSubgroup K}

/-- Underlying compact inclusion for a field extension. -/
def openIncl (h : B ≤ A) : B →ₜ* A :=
  B.subtypeₜ.codRestrict A fun x ↦ h x.2

/-- The time-group inclusion for a field extension. -/
def subincl (h : B ≤ A) : TimeGroup B →ₜ* TimeGroup A := map (openIncl h)

lemma openEmbedding_openIncl (h : B ≤ A) : IsOpenEmbedding (openIncl h) :=
  IsOpenEmbedding.of_comp _ A.isOpen.isOpenEmbedding_subtypeVal
    B.isOpen.isOpenEmbedding_subtypeVal

lemma openEmbedding_subincl (h : B ≤ A) : IsOpenEmbedding (subincl h) :=
  IsOpenEmbedding.id.prodMap (openEmbedding_openIncl h)

variable [IsTopologicalGroup K] [CompactSpace K]

instance (h : B ≤ A) : (openIncl h).toMonoidHom.range.FiniteIndex :=
  OpenSubgroup.finiteIndex (⟨_, (openEmbedding_openIncl h).isOpen_range⟩ : OpenSubgroup A)

instance (h : B ≤ A) : (subincl h).toMonoidHom.range.FiniteIndex := finiteIndex_map _

end TimeGroup

namespace Harmonic

open Complex

variable [IsTopologicalGroup K] [CompactSpace K]
    (H : Harmonic K) (d : Fin 3)
    {C B A : OpenSubgroup K}

/-- P3 §2 prop:induction, transitivity below. -/
def MInd (h : B ≤ A) (X : FRep ℂ (TimeGroup B)) (t : ℝ) :
    H.M d A (X.ind (subincl h).toMonoidHom) t ≃ₗ[ℂ] H.M d B X t :=
  X.indHomEquiv (((H.base d).timeTwist (I * t)).resTime A).rep
    (f := (subincl h).toMonoidHom) (openEmbedding_subincl h).injective

theorem MInd_apply (h : B ≤ A) (X : FRep ℂ (TimeGroup B)) (t : ℝ) (m) (x : X) :
    H.MInd d h X t m x =
      m (X.indUnit (f := (subincl h).toMonoidHom) (openEmbedding_subincl h).injective x) :=
  rfl

theorem MInd_natural (h : B ≤ A) {X Y : FRep ℂ (TimeGroup B)} (f : X.Hom Y) (t : ℝ)
    (m : H.M d A (Y.ind (subincl h).toMonoidHom) t) :
    H.MInd d h X t (m.comp (f.ind (subincl h).toMonoidHom)) = (H.MInd d h Y t m).comp f := by
  apply DFunLike.ext
  intro x
  exact congrArg m (f.ind_unit (f := (subincl h).toMonoidHom)
    (openEmbedding_subincl h).injective x)

def indTrans (h : C ≤ B) (h' : B ≤ A) (X : FRep ℂ (TimeGroup C)) :
    ((X.ind (subincl h).toMonoidHom).ind (subincl h').toMonoidHom).Equiv
      (X.ind (subincl (h.trans h')).toMonoidHom) :=
  X.indTrans (subincl h).toMonoidHom (subincl h').toMonoidHom

theorem MInd_trans (h : C ≤ B) (h' : B ≤ A) (X : FRep ℂ (TimeGroup C)) (t : ℝ)
    (m : H.M d A (X.ind (subincl (h.trans h')).toMonoidHom) t) :
    H.MInd d h X t (H.MInd d h' _ t
      (m.comp (indTrans h h' X).toIntertwiningMap)) = H.MInd d (h.trans h') X t m := by
  apply DFunLike.ext
  intro x
  rw [MInd_apply, MInd_apply, MInd_apply]
  exact congrArg m (X.indTrans_unit
    (f := (subincl h).toMonoidHom) (g := (subincl h').toMonoidHom)
    (openEmbedding_subincl h).injective (openEmbedding_subincl h').injective x)

end Harmonic

end OAI.NumberTheory.Langlands
