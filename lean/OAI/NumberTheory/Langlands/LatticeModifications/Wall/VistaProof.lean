module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Vista
public import OAI.NumberTheory.Langlands.AG.WP.Geometry
public import OAI.NumberTheory.Langlands.AG.WP.Normal
public import OAI.NumberTheory.Langlands.AG.NormalChartedAPI
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.RelativeProp
import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.WP.Pullback
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic

/-!
# Geometry of the land
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Space
namespace Fan

open Langlands

variable (f : Fan S)

lemma bundle_forms (j : S.Panel) : (S.landForms j).IsBundle :=
  (QC.free_hasRank _ _).isBundle

lemma wp_geometry [WP.API] : WP.Geometry f.w S.landForms := WP.geometry _ bundle_forms

lemma proj [WP.API] : ProjMap (toPt f.wp) :=
  ⟨f.wp_geometry.proper_π, _, f.wp_geometry.relAmple⟩

section
variable [WP.API] [WP.NormalAPI] [ChartedNormalizationAPI R.k]

lemma land_normal : NormalP f.land := by
  have : IsScheme f.wp := f.wp_geometry.scheme
  exact NormalP.perfection _ (WP.normal _ bundle_forms (NormalP.pt _))

variable [ChartedAPI R.k]

private lemma normal_prod_aux {X : Space R.k} (hc : PerfectQP X) (h : NormalP X) :
    NormalP (X ×ₛ f.land) := by
  have := hc.qcSepScheme
  have := hc.charted.isPerfect R.p
  have := (PerfectQP.pt (k := R.k) R.p).charted.isPerfect R.p
  let E := WP.pulled X.toPt S.landForms
  have he (i) : (E i).IsBundle := (QC.free_hasRank X (S.Seat i)).isBundle
  have := (WP.geometry f.w he).scheme
  have hw : NormalP ((WP.space f.w E).perfection R.p) :=
    (WP.normal _ he h).perfection _
  have pb : IsPullback ((WP.π f.w E).perfection R.p ≫ perfection.proj ..)
      ((WP.pullback f.w X.toPt S.landForms).perfection R.p) X.toPt (toPt f.land) :=
    ((WP.isPullback f.w X.toPt S.landForms).flip.perfection R.p).of_iso (.refl _)
      (asIso (perfection.proj ..)) (.refl _) (asIso (perfection.proj ..)) rfl rfl rfl rfl
  exact hw.of_iso (IsPullback.isoIsPullback _ _ (prod.isPullback ..) pb)

lemma normal_prod {X : Space R.k} (hc : Charted X) (h : NormalP X) :
    NormalP (X ×ₛ f.land) := by
  obtain ⟨Y, a, ha, hs⟩ := hc.atlas
  let b : Y ×ₛ f.land ⟶ X ×ₛ f.land := prod.lift (prod.fst ≫ a) prod.snd
  have pb : IsPullback prod.fst b a prod.fst :=
    .of_bot (prod.isPullback ..) rfl (prod.isPullback ..)
  refine (f.normal_prod_aux ha.domain (h.etale ha.etale)).descend
    (ChartedAPI.etale_base ha.etale pb) (fun y => ?_)
  obtain ⟨x, e⟩ := hs (ptMap prod.fst y)
  obtain ⟨z, -, rfl⟩ := pb.exists_pt _ _ e
  exact ⟨_, rfl⟩
end

lemma γ_homeo : IsHomeomorph (ptMap f.γ) := (PerfectEquiv.proj R.p f.wp).isHomeomorph

lemma seat_sum (S : Shape R) : ∑ j, Nat.card (S.Seat j) = S.dim := by
  simp_rw [Seat, Nat.card_eq_fintype_card, Step.card_upperIdx]
  exact Fintype.sum_sigma _

variable [WP.API]

lemma wp_pure : PureDim f.wp S.dim := by
  rw [← seat_sum]
  let q := f.wp_geometry.pure_π (fun j => QC.free_hasRank (pt R.k) (S.Seat j))
  exact q (Field.toIsField R.k) (K := baseAlg R.k)
    (u := 𝟙 _) (p := toPt _ ≫ (ptIso R.k).hom) (q := (ptIso R.k).inv)
    (.of_horiz_isIso ⟨rfl⟩)

lemma γ_affine [TargetLocal (k := R.k) Affine] : Affine f.γ := by
  have : IsScheme f.wp := f.wp_geometry.scheme
  exact perfection.affine_proj ..

lemma irreducible : IrreducibleSpace f.land.Pt := by
  let e₀ : PrimeSpectrum R.k ≃ₜ (pt R.k).Pt :=
    ((ptHomeo (ptIso R.k)).trans (ptSpec _)).symm
  have : IrreducibleSpace (pt R.k).Pt := e₀.surjective.irreducibleSpace e₀.continuous
  have : IrreducibleSpace f.wp.Pt := f.wp_geometry.irreducible inferInstance
  let e := (f.γ_homeo.homeomorph _).symm
  exact e.surjective.irreducibleSpace e.continuous

lemma dense_boundary : Dense f.boundary.nonvanishing := by
  change Dense ((WP.boundary ..).pull f.γ).nonvanishing
  rw [QC.Sec.nonvanishing_pull _ (WP.line ..).isLine.isBundle]
  exact f.wp_geometry.dense_u.preimage f.γ_homeo.isOpenMap

lemma pqpProp [ChartedAPI R.k] : PQPProper (toPt f.land) := by
  have := (PerfectQP.pt (k := R.k) R.p).charted.isPerfect R.p
  exact (f.proj.pqpProper R.p).comp (.of_isIso (perfection.proj R.p _))

end Fan

lemma vistaAPI [WP.API] [WP.NormalAPI] [ChartedAPI R.k] [ChartedNormalizationAPI R.k]
    [TargetLocal (k := R.k) Affine] [AmpleAPI] : VistaAPI S where
  vista f := by
    have hp := f.proj.qp.perfection R.p
    exact
      { perfectQP := hp
        charted := hp.charted
        normal := f.land_normal
        irreducible := f.irreducible
        proper := f.pqpProp
        ample := f.wp_geometry.relAmple.pull f.γ_affine.quasiAffine
        pure := f.wp_pure.of_homeo (f.γ_homeo.homeomorph _).symm
        dense := f.dense_boundary }

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
