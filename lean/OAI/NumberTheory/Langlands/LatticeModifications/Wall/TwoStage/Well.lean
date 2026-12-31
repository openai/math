module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage.Wash
public import OAI.NumberTheory.Langlands.AG.UltraCharted
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.TwoStageGlue
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.AlgebraicGeometry.Langlands.CFF.FunctionField.PerfectLift
import OAI.AlgebraicGeometry.Langlands.CFF.Affine
import OAI.NumberTheory.Langlands.UFrame.UltraFp

/-! # Lifting washes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage

open AlgebraicGeometry.Langlands
open AG Space _root_.CategoryTheory IsLocalRing Filter UFrame
open scoped Ultra

private lemma eq_of_etch {k : Type} [Field k] {X Y : Space k} {j : X ⟶ Y}
    (h : Etale j) {A : CommAlgCat.{0} k} [IsLocalRing A] {K : Type} [Field K] [Algebra k K]
    (ρ : A ⟶ CommAlgCat.of k K) (loc : IsLocalHom ρ.hom)
    {x y : X A} (e : j.app x = j.app y) (he : X.map ρ x = X.map ρ y) : x = y := by
  let z : pb j j A := ⟨(x,y),e⟩
  have hp : primeMap ρ ⊥ = closedPoint A := by
    ext a
    change ρ.hom a = 0 ↔ ¬ IsUnit a
    rw [← isUnit_map_iff ρ.hom, isUnit_iff_ne_zero, not_not]
  have hit : point z (closedPoint A) ∈ Set.range (ptMap (diagonal j)) := by
    rw [← hp, ← point_map]
    exact ⟨point (X.map ρ x) ⊥,
      congrArg (point · ⊥) (Subtype.ext (Prod.ext rfl he))⟩
  obtain ⟨t,ht⟩ := h.etale_diag.exists_lift_localRing z hit
  exact (congrArg (·.val.1) ht.symm).trans (congrArg (·.val.2) ht)

variable {G : Ground} {F : FieldOver G} {I : Type} {U : UFrame I} (T : TwoStage F U)

lemma wash_lift_chart [UltraCharted G.k] [ChartedAPI G.k]
    {Y : Space G.k} (v : Charted Y) {A : G.Alg} {j : Spec A ⟶ Y} (h : PQPChart j)
    (p : A ⟶ T.AO) {x} (hw : T.Wash (j.app p) x) :
    ∃ f, T.stub f = p ∧ ∀ᶠ i in U.f, j.app (f i) = x i := by
  obtain ⟨z,rep,e⟩ := hw
  have l : IsLocalHom T.oL.hom := inferInstanceAs (IsLocalHom T.residue)
  obtain ⟨a,a_eq,g⟩ := h.etale.lift_chart (F.v_vClosed U) (T.vO ≫ T.oL)
    (by rw [oL_wash]; exact inferInstanceAs (IsLocalHom (F.vRes U))) z (p ≫ T.oL) (by rw [Y.map_comp,e]; exact j.naturality ..)
  have ao : IsLocalRing T.AO := T.o_vClosed.isLocal
  have q : a ≫ T.vO = p := eq_of_etch h.etale T.oL l ((j.naturality ..).trans (a_eq ▸ e)) g

  obtain ⟨f,r⟩ := (h.domain.charted.repExact U F.ball_vClosed).reps a
  refine ⟨f,?_,((v.repExact U F.ball_vClosed).eq_iff (r.app j) rep).mp a_eq⟩
  ext t
  exact (congrArg T.vO (rep_affine.mp r t).symm).trans (ConcreteCategory.congr_hom q t)


open CommAlgCat

lemma stub_suri {A : G.Alg} (h : Algebra.FiniteType G.k A) (p : A ⟶ T.AO) :
    ∃ f, T.stub f = p := by
  have : Algebra.FinitePresentation G.k A :=
    Algebra.FinitePresentation.of_finiteType.mp h
  obtain ⟨_,t,_,e,_⟩ := T.exists_section
  obtain ⟨f,r⟩ := (RepExact.affine U F.ring A).reps (p ≫ ofHom t)
  refine ⟨f,?_⟩
  ext x
  exact (congrArg T.vO (rep_affine.mp r x).symm).trans (e _)

lemma reg_well {D : CFF.FunctionField G.k} {L : Set D.Places} (h : L.Finite)
    (p : D.Reg L ⟶ T.AO) : ∃ f, T.stub f = p := by
  obtain ⟨g,e⟩ := T.stub_suri (A := of G.k (CFF.affine L)) (CFF.finiteType_affine h)
    (ofHom (D.inclReg L) ≫ p)
  choose f r using fun i => D.exists_liftReg G.p (g i).hom
  have : PerfectRing T.AO G.p := inferInstanceAs (PerfectRing T.O G.p)
  refine ⟨fun i => ofHom (f i),?_⟩
  exact hom_ext (D.homReg_ext G.p (fun y =>
    (congrArg T.drip (funext fun i => r i y)).trans (ConcreteCategory.congr_hom e y)))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage
