module

public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-! # Analytic continuity for SFT morphisms -/

@[expose] public section

noncomputable section

open CategoryTheory Topology

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {X Y : SFT S}

section

variable (f : X ⟶ Y) (s : S.pt ℂ)

/-- The induced map on analytic points is continuous. -/
lemma Hom.continuous_pt : Continuous (f.pt : X.pt s → Y.pt s) :=
  f.hom.continuous_an f.over

lemma Hom.isEmbedding_pt [IsPreimmersion f.hom] :
    IsEmbedding (f.pt : X.pt s → Y.pt s) :=
  f.hom.isEmbedding_an f.over

lemma Hom.isOpenEmbedding_pt [IsOpenImmersion f.hom] :
    IsOpenEmbedding (f.pt : X.pt s → Y.pt s) :=
  f.hom.isOpenEmbedding_an f.over

lemma Hom.isClosedEmbedding_pt [IsClosedImmersion f.hom] :
    IsClosedEmbedding (f.pt : X.pt s → Y.pt s) :=
  f.hom.isClosedEmbedding_an f.over

end

/-- Analytic points preserve binary products. -/
def prodPtHomeo (X Y : SFT S) (s : S.pt ℂ) :
    (X.prod Y).pt s ≃ₜ X.pt s × Y.pt s where
  toEquiv := prodPtEquiv X Y s
  continuous_toFun := (Hom.continuous_pt _ _).prodMk (Hom.continuous_pt _ _)
  continuous_invFun := by
    let e := (prod_pb X Y).anProdHomeomorph (s := s) (fst _ _).over
    apply e.isEmbedding.continuous_iff.mpr
    exact continuous_id.congr (fun x => ((prodPtEquiv X Y s).apply_symm_apply x).symm)

variable {s : S.pt ℂ}

lemma prodPtHomeo_apply (x : (X.prod Y).pt s) :
    prodPtHomeo X Y s x = ((fst _ _).pt x, (snd _ _).pt x) := rfl

lemma prodPtHomeo_symm_apply (x : X.pt s × Y.pt s) :
    (prodPtHomeo X Y s).symm x = pairPt x.1 x.2 := rfl

lemma continuous_pairPt {T : Type*} [TopologicalSpace T]
    {x : T → X.pt s} {y : T → Y.pt s} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => pairPt (x t) (y t)) :=
  (prodPtHomeo X Y s).symm.continuous.comp (hx.prodMk hy)

lemma Hom.mem_range_analytic_pt (f : X ⟶ Y) [SurjectiveOnStalks f.hom] (y : Y.pt s) :
    y ∈ Set.range f.pt ↔ y.val.support ∈ Set.range f.hom := by
  change y ∈ Set.range (f.hom.an f.over) ↔ _
  rw [Scheme.Hom.range_an_support]
  rfl

end AlgebraicGeometry.SFT
