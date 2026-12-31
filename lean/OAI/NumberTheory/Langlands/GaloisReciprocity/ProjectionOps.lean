module

public import OAI.ArithmeticGeometry.Langlands.MarkerAPI
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Selection.Projected
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Parity
public import OAI.NumberTheory.Langlands.GeomAPI
public import OAI.NumberTheory.Langlands.FrobAPI

import OAI.NumberTheory.Langlands.FRep.Semisimple
import OAI.NumberTheory.Langlands.FRep.Frobenius
import OAI.NumberTheory.Langlands.FRep.WeightsInd
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FRep.FRepClassSimple
import OAI.NumberTheory.Langlands.FRep.FRepRestriction

/-!
# Projection of constituents across adjunctions

Operations on Semisimple Geometric representations of various
weights, adjunction transport for projection, and isometry using
weight zero over ℚ.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}

class TensorSS : Prop where
  tensor {k G : Type} [Field k] [CharZero k] [Group G]
    {X Y : FRep k G} : X.Semisimple → Y.Semisimple → (X.tensor Y).Semisimple

namespace Selection
variable [PeriodRings] {w u : ℤ} {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E}

section

variable [GeoAPI]

lemma Good.one : Good ι 0 (1 : FRep (QpBar p) (AbsGal F)) :=
  ⟨FRep.semisimple_one, FRep.geometric_one, FRep.hasWeight_one⟩

lemma Test.one : Test ι 0 (1 : FRep (QpBar p) (AbsGal F)) (1 : Param (ZF K e)) :=
  ⟨Good.one, Satake.one ..⟩

lemma Good.dual (h : Good ι w X) : Good ι (-w) X.dual :=
  ⟨h.ss.dual, h.geom.dual, h.wt.dual⟩

lemma Test.dual (h : Test ι w X P) : Test ι (-w) X.dual P.dual :=
  ⟨h.toGood.dual, h.sat.dual⟩

variable [TensorSS]

lemma Good.tensor (h : Good ι w X) (h' : Good ι u Y) :
    Good ι (w+u) (X.tensor Y) :=
  ⟨TensorSS.tensor h.ss h'.ss, h.geom.tensor h'.geom, h.wt.tensor h'.wt⟩

lemma Test.tensor (h : Test ι w X P) (h' : Test ι u Y Q) :
    Test ι (w+u) (X.tensor Y) (P*Q) :=
  ⟨h.toGood.tensor h'.toGood, h.sat.tensor h'.sat⟩

lemma Projected.tensor [AdjAPI K] (h : Projected ι w X P) (h' : Test ι u Y Q) :
    Projected ι (u+w) (Y.tensor X) (Q*P) :=
  h.map _ _
    (fun hy => h'.toGood.tensor hy)
    (fun hy => (h'.tensor hy).sat)
    (fun _ _ hle => by
      obtain ⟨_, rfl⟩ := exists_add_of_le hle
      rw [mul_add]; exact le_self_add)
    (fun hz =>
      ⟨_, _, by simpa using hz.tensor h'.dual, FRep.homDim_tensor_right ..,
        by rw [AdjRules.mul, Param.dual_dual, mul_comm Q]⟩)

lemma Projected.mul [AdjAPI K] (h : Projected ι w X P) (h' : Test ι 0 Y Q) :
    Projected ι w (X.tensor Y) (P * Q) := by
  have hs := h.tensor h'
  rw [zero_add, mul_comm] at hs
  exact ⟨by simpa using h.toGood.tensor h'.toGood, hs.occurs,
    fun hY => (hs.pairing hY).trans ((FRep.Iso.refl _).homDim (Y.tensor_comm X))⟩

end

omit [PeriodRings] in
lemma hom_galInd (f : ClosureHom E F) (X : FRep (QpBar p) (AbsGal F))
    (Z : FRep (QpBar p) (AbsGal E)) :
    Z.homDim (X.galInd f) = (Z.galRes f).homDim X :=
  FRep.homDim_ind ..

omit [PeriodRings] in
lemma hom_galRes (f : ClosureHom E F) (X : FRep (QpBar p) (AbsGal F))
    (Z : FRep (QpBar p) (AbsGal E)) :
    X.homDim (Z.galRes f) = (X.galInd f).homDim Z :=
  (FRep.homDim_ind_left _ _ (f.injective_galMap f.finite)).symm

lemma Good.res [GeoAPI] (h : Good ι w X) (f : ClosureHom F E) :
    Good ι w (X.galRes f) :=
  ⟨(X.semisimple_comp_iff_of_finiteIndex _).mpr h.ss, h.geom.galRes _,
   h.wt.galRes h.geom.finitelyRamified _⟩

lemma Good.ind [IndGeomAPI] [IndFrobAPI] (h : Good ι w X) (f : ClosureHom E F) :
    Good ι w (X.galInd f) :=
  ⟨h.ss.ind _, h.geom.galInd _, h.wt.galInd h.geom.finitelyRamified _⟩

variable [SatakeAPI K]

lemma Test.res [GeoAPI] (h : Test ι w X P) (a : MotionArc K e e') :
    Test ι w (X.galRes a.f) (P.comp a.map) :=
  ⟨h.toGood.res _, h.sat.res h.geom.finitelyRamified _⟩

lemma Test.ind [IndGeomAPI] [IndFrobAPI] (h : Test ι w X P) (a : MotionArc K e' e) :
    Test ι w (X.galInd a.f) (P.ind a.map) :=
  ⟨h.toGood.ind _, h.sat.ind h.geom.finitelyRamified _⟩

variable [AdjAPI K] [GeoAPI] [IndGeomAPI] [IndFrobAPI]

lemma Projected.ind (h : Projected ι w X P) (a : MotionArc K e' e) :
    Projected ι w (X.galInd a.f) (P.ind a.map) :=
  h.map _ _ (fun hy => hy.ind _) (fun hy => (hy.ind a).sat)
    (fun _ _ hle => AdjRules.ind_mono a hle)
    (fun hz => ⟨_, _, hz.res a, hom_galInd .., AdjRules.ind_right ..⟩)

lemma Projected.res (h : Projected ι w X P) (a : MotionArc K e e') :
    Projected ι w (X.galRes a.f) (P.comp a.map) :=
  h.map _ (fun R => R.comp a.map) (fun hy => hy.res _) (fun hy => (hy.res a).sat)
    (fun _ _ hle => by
      obtain ⟨_, rfl⟩ := exists_add_of_le hle
      dsimp only
      rw [Param.comp_add]; exact le_self_add)
    (fun hz => ⟨_, _, hz.ind a, hom_galRes .., (AdjRules.ind ..).symm⟩)

variable [TensorSS]

/-- Pairing preservation over an extension, at any weight, from pairing
preservation at weight zero. -/
lemma PairLaw.transport (h : PairLaw K e' ι 0) (a : MotionArc K e' e) :
    PairLaw K e ι w := by
  intro X Y P Q hY hX
  have hd : Test ι 0 (Y.dual.tensor X) (Q.dual*P) := by simpa using hY.dual.tensor hX
  have he := h Test.one (hd.ind a)
  rw [AdjRules.ind_right, Param.comp_one, mul_comm Q.dual, ← AdjRules.mul, one_mul,
    hom_galInd, show (1 : FRep (QpBar p) (AbsGal E)).galRes a.f = 1 from rfl,
    ← FRep.homDim_eq_invariant] at he
  exact he

end Selection

variable [PeriodRings] {w : ℤ}

class ArtGeo : Prop where
  geometric {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)} :
    X.OpenKer → X.Geometric

lemma LineMatch.test (h : LineMatch ι X P w) : Selection.Test ι w X P :=
  ⟨⟨(FRep.simple_of_dim_one h.dim).semisimple, h.geometric, h.hasWeight⟩, h.satake⟩

namespace Selection

open ArithmeticGeometry.Langlands

variable [ArtGeo] [SatakeAPI K] {r : ClosureHom ℚ ℚ}

lemma Test.artin (ho : X.OpenKer) (hs : X.Semisimple) :
    Test ι 0 X (aut K e ι X) :=
  ⟨⟨hs, ArtGeo.geometric ho,
    FRep.hasWeight_of_finite (by simpa using ho.finite_image isCompact_univ)⟩,
    satake_artin _ _ _ ho⟩

variable [GeoAPI] [IndGeomAPI] [IndFrobAPI] [TensorSS]

lemma Projected.mark [AdjAPI K] (h : Projected ι w X P)
    (a : MotionArc K r e) (hd : Y.dim = 1) (ho : Y.OpenKer) :
    Projected ι w ((X.tensor Y).galInd a.f) ((P * aut K e ι Y).ind a.map) :=
  (h.mul (Test.artin ho (FRep.simple_of_dim_one hd).semisimple)).ind a

/-- Approximate by inducing with a marker character, then restricting
and untwisting. On induction we need matches only for marked inductions. -/
lemma descends [MarkerAPI] (a : MotionArc K r e)
    (hpair : PairLaw K e ι w) (hX : Good ι w X) (hs : X.Simple)
    (marks : ∀ Y : FRep (QpBar p) (AbsGal F), Y.dim = 1 → Y.OpenKer →
      let Z := (X.tensor Y).galInd a.f
      Good ι w Z → ∃ Q : Param (ZF K r), Test ι w Z Q) :
    ∃ P : Param (ZF K e), P.Simple ∧ Projected ι w X P := by
  apply exists_projected hX hpair
  intro s h
  obtain ⟨χ, ho, _, hχ⟩ := MarkerAPI.exists_marker a.f (s.finite_toSet.insert X) (by
    rintro Y (rfl | hy)
    · exact hX.geom.finitelyRamified
    · exact (h _ hy).geom.finitelyRamified)
  have hl' : (FRep.line χ).OpenKer := FRep.openKer_one.twist χ ho
  have hl := Test.artin (K := K) (e := e) (ι := ι) hl' (FRep.semisimple_line _)
  have hx := (hX.tensor hl.toGood).ind a.f
  rw [add_zero] at hx
  obtain ⟨_, hm⟩ := marks _ (FRep.dim_line _) hl' hx
  have hn := hl.dual.tensor (hm.res a)
  rw [neg_zero, zero_add] at hn
  suffices hpair' : ∀ Y ∈ insert X (s : Set _),
      Y.homDim ((FRep.line χ).dual.tensor (((X.tensor (FRep.line χ)).galInd a.f).galRes a.f)) =
        Y.homDim X by
    refine ⟨_, _, hn, ?_, fun Y hy => hpair' Y (.inr hy)⟩
    rw [hn.ss.homDim_comm hX.ss, hpair' X (.inl rfl), hs.homDim_self]
  intro Y hy
  rw [← FRep.homDim_tensor_left, hom_galRes]
  exact (((Y.tensor_line χ).ind _).homDim ((X.tensor_line χ).ind _)).trans
    (hχ Y hy X (.inl rfl))

end Selection
end OAI.NumberTheory.Langlands.GaloisReciprocity
