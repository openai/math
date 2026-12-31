module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VistaProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cabin
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
import OAI.NumberTheory.Langlands.AG.Pure
public import OAI.NumberTheory.Langlands.Buoy
public import OAI.NumberTheory.Langlands.AG.NormalChartedAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.ProductOpen
import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.RoomBasis

/-!
# Buoyancy of perfected affine space
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands
open Langlands.AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Space

variable (G : Ground)

private lemma over_field (ι : Type) (A : G.Alg) [IsDomain A] :
    IrreducibleSpace (Spec A ×ₛ (G.unitFlat ι).perfection G.p).Pt := by
  have sq := (prod.isPullback (Spec A) (G.unitFlat ι))
  have sq' := (AffSpace.isPullback (toPt (Spec A)) ι).flip
  let a := AffSpace.Poly A ι
  let e := ptHomeo ((sq.isoIsPullback _ _ sq') ≪≫ (asIso (AffSpace.ofSpec A ι)).symm)
  have h := (PerfectEquiv.proj G.p (G.unitFlat ι)).base (prod.map_snd_pb (Spec A) _)
  let d := (h.isHomeomorph.homeomorph.trans e).trans (ptSpec a)
  have : IsDomain a := inferInstanceAs (IsDomain (MvPolynomial ι A))
  exact d.symm.surjective.irreducibleSpace d.symm.continuous

private lemma fiber_preirreducible (ι : Type) (V : Space G.k) (x : V.Pt) :
    IsPreirreducible
      (ptMap (prod.fst (Y := (G.unitFlat ι).perfection G.p)) ⁻¹' {x}) := by
  obtain ⟨A, hA, sub, g, h⟩ :
      ∃ (A : G.Alg) (_ : IsDomain A) (_ : Subsingleton (Spec A).Pt) (g : Spec A ⟶ V),
        x ∈ Set.range (ptMap g) := by
    induction x with | point A v p =>
    exact ⟨residueAlg p, inferInstance, (ptSpec _).injective.subsingleton,
      ofPoint (V.map (toResidue p) v), (ptSpec _).symm ⊥, by simp⟩
  let Y := (G.unitFlat ι).perfection G.p
  let u := prod.map g (𝟙 Y)
  obtain ⟨p, rfl⟩ := h
  have sq := prod.map_fst_pb g Y
  have e : ptMap (prod.fst (Y := Y)) ⁻¹' {ptMap g p} = Set.range (ptMap u) := by
    ext z
    constructor
    · intro (eq : ptMap prod.fst z = _)
      obtain ⟨t, _, ht⟩ := sq.exists_pt p z eq.symm
      exact ⟨_, ht⟩
    · rintro ⟨w, rfl⟩
      change ptMap prod.fst (ptMap (prod.map ..) _) = _
      rw [← ptMap_comp, ← sq.w, ptMap_comp, Subsingleton.elim (ptMap prod.fst w) p]
  rw [e]
  have := over_field G ι A
  simpa using PreirreducibleSpace.isPreirreducible_univ.image _ (continuous_ptMap u).continuousOn

public lemma floatAPI [AmpleAPI] [ChartedAPI G.k] [ChartedNormalizationAPI G.k] :
    FloatAPI G := by
  constructor
  intro ι fin
  let Y := (G.unitFlat ι).perfection G.p
  have : Buoyant Y.toPt := by
    apply Buoyant.toPt
    intro V h
    refine ⟨h.prod (((G.unitFlat_qp ι).perfection G.p).charted),
      isOpenMap_prod_fst _ _, fiber_preirreducible _ _ _, ?_⟩
    intro n
    exact n.prod_smooth G.p h (AffSpace.smooth_π ..)
  exact (Buoyant.of_isIso (G.meadowPerf ι)).comp this

public lemma terrainAPI [WP.API] [WP.NormalAPI] [ChartedNormalizationAPI R.k]
    [ChartedAPI R.k] : TerrainAPI S where
  normal f := f.normal_prod
  dense _ _ h := h.preimage (isOpenMap_prod_fst _ _)
  pure hx hy := hx.pureDim_prod hy
  nz X := by
    rw [Ground.generic_eq]
    exact congrArg (·ᶜ) (R.toGround.coordinate.zeroSet_pull X.t)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
