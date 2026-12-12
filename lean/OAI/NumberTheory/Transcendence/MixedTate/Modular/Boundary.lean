module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Cusp
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KugaOps
public import OAI.NumberTheory.Transcendence.Geo.PD.An
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! # The boundary of a modular curve model -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel

variable {M : ℕ} (S : CurveModel M)

instance : IsProper S.X.π := IsProjective.isProper _
instance : IsQuasiProjective S.X.π := IsProjective.isQuasiProjective _

/-- Boundary: reduced complement. -/
def BD : SchFT ℚ :=
  S.X.closedSub (.vanishingIdeal S.inc.hom.opensRange.compl)

def bd : S.BD ⟶ S.X :=
  S.X.closedImm (.vanishingIdeal S.inc.hom.opensRange.compl)

theorem pdPair : SFT.PDPair S.bd S.inc 1 where
  toTruePair := S.inc.truePair_vanishingIdeal
  proper := inferInstance
  smooth := inferInstance
  dim := S.dim_Y

instance : IsClosedImmersion S.bd.hom := S.pdPair.closed

instance : IsReduced S.BD.X :=
  inferInstanceAs (IsReduced
    (Scheme.IdealSheafData.vanishingIdeal S.inc.hom.opensRange.compl).subscheme)

attribute [irreducible] bd BD

instance : IsProjective S.BD.π := by
  have := IsProjective.of_isClosedImmersion S.bd.hom
  rw [← S.bd.over]; infer_instance

instance : IsProper S.BD.π := IsProjective.isProper _
instance : IsQuasiProjective S.BD.π := IsProjective.isQuasiProjective _

theorem bd_inj : Function.Injective (S.bd.an Qc) :=
  (S.pdPair.toTruePair.closed_an _).injective

theorem range_bd :
    Set.range (S.bd.an Qc) = (Set.range (S.inc.an Qc))ᶜ := by
  rw [S.pdPair.toTruePair.range_an, compl_compl]

theorem range_bd_disk :
    Set.range (S.bd.an Qc) = Set.range (fun γ => S.disk γ 0) :=
  S.range_bd.trans S.cusps

instance : Finite (S.BD.pt Qc) :=
  (Set.finite_range_iff S.bd_inj).mp (by rw [range_bd_disk]; exact S.finite_cusps)

private theorem smooth_of_finite_an (X : SchFT ℚ) [IsReduced X.X]
    [Finite (X.pt Qc)] : Smooth X.π := by
  have := LocallyOfFiniteType.jacobsonSpace X.π
  have hd : DiscreteTopology X.X := JacobsonSpace.discreteTopology <|
    (Set.finite_range (fun p : X.pt Qc => p.val.support)).subset fun _ hx =>
      X.π.exists_geom_of_closed Qc hx
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  exact SetLike.coe_injective (by
    rw [← (isClosed_discrete (X.π.smoothLocus : Set X.X)).closure_eq]
    exact X.π.dense_smoothLocus_of_perfectField.closure_eq)

instance : Smooth S.BD.π := smooth_of_finite_an _

def cusp (γ : SL(2,ℤ)) : S.BD.pt Qc :=
  (show S.disk γ 0 ∈ Set.range (S.bd.an Qc) from S.range_bd_disk ▸ ⟨γ,rfl⟩).choose

lemma bd_cusp (γ : SL(2,ℤ)) : S.bd.an Qc (S.cusp γ) = S.disk γ 0 :=
  (show S.disk γ 0 ∈ Set.range (S.bd.an Qc) from S.range_bd_disk ▸ ⟨γ,rfl⟩).choose_spec

lemma surjective_cusp : Function.Surjective S.cusp := by
  intro x
  obtain ⟨γ,hγ⟩ := S.range_bd_disk.subset (Set.mem_range_self x)
  exact ⟨γ, S.bd_inj ((S.bd_cusp γ).trans hγ)⟩

open CongruenceSubgroup

lemma cusp_eq {γ} (h : γ ∈ Gamma1 M) : S.cusp γ = S.cusp 1 :=
  S.bd_inj (by rw [bd_cusp, bd_cusp, center_eq _ _ h])

theorem exists_diamondBD (g : Gamma0 M) :
    ∃ d : S.BD ⟶ S.BD, d ≫ S.bd = S.bd ≫ S.diamondX g := by
  refine SFT.exists_lift_of_reduced _ _ ?_
  rintro _ ⟨x,rfl⟩
  refine (S.BD.denseRange_geom Qc).induction_on x
    (S.bd.hom.isClosedEmbedding.isClosed_range.preimage (Scheme.Hom.continuous _)) ?_
  intro y
  obtain ⟨γ,rfl⟩ := S.surjective_cusp y
  refine ⟨(S.cusp (g.val * γ)).val.support, ?_⟩
  exact congrArg (fun z => z.val.support) (show S.bd.an Qc (S.cusp (g.val * γ)) =
    (S.diamondX g).pt (S.bd.an Qc (S.cusp γ)) by rw [bd_cusp, bd_cusp, diamondX_disk])

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
