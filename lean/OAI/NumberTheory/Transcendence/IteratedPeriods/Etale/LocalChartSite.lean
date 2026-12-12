module

public import OAI.NumberTheory.Transcendence.Deep.Et.Gen
public import OAI.NumberTheory.Transcendence.Geo.An.SFT
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Topos.OverSite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-! # Pointed étale charts over a field -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.LocalChart

open AlgebraicGeometry CategoryTheory Limits MorphismProperty

variable {K : Type} [Field K]

abbrev etaleFiniteType : MorphismProperty Scheme.{0} := @Etale ⊓ @IsSFT

lemma etaleFiniteType_of_comp {X Y Z : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : etaleFiniteType g) (h : etaleFiniteType (f ≫ g)) : etaleFiniteType f := by
  have : Etale g := hg.1
  have : IsSFT g := hg.2
  have : Etale (f ≫ g) := h.1
  have : IsSFT (f ≫ g) := h.2
  exact ⟨Etale.of_comp f g, IsSFT.of_comp f g⟩

def etaleChartProperty : MorphismProperty (Over (Sp K)) := etaleFiniteType.inverseImage (Over.forget _)

instance : (etaleChartProperty (K := K)).IsMultiplicative := by
  let _ : etaleFiniteType.IsMultiplicative :=
    MorphismProperty.IsMultiplicative.inf (P := @Etale) (Q := @IsSFT)
  unfold etaleChartProperty
  infer_instance

instance : (etaleChartProperty (K := K)).IsStableUnderBaseChange where
  of_isPullback sq h := by
    let _ : etaleFiniteType.IsStableUnderBaseChange :=
      MorphismProperty.IsStableUnderBaseChange.inf (P := @Etale) (Q := @IsSFT)
    exact of_isPullback (P := etaleFiniteType) (sq.map (Over.forget _)) h

instance : (etaleChartProperty (K := K)).HasOfPostcompProperty etaleChartProperty where
  of_postcomp _ _ := etaleFiniteType_of_comp

abbrev overSpectrum (X : SchFT K) := Over.mk X.π

abbrev Chart (X : SchFT K) := OverChart etaleChartProperty (overSpectrum X)

variable {X : SchFT K} {s : (Sp K).pt ℂ} {U V : Chart X}

abbrev scheme (U : Chart X) : SchFT K where
  X := U.left.left
  π := U.left.hom
  sft := by
    have : IsSFT U.hom.left := U.prop.2
    rw [← Over.w U.hom]
    exact inferInstanceAs (IsSFT (U.hom.left ≫ X.π))

abbrev toBase (U : Chart X) : scheme U ⟶ X := ⟨_, Over.w U.hom⟩

instance (U : Chart X) : Etale (toBase U).hom := U.prop.1

abbrev chartMap (i : V ⟶ U) : scheme V ⟶ scheme U := ⟨_, Over.w i.left⟩

lemma chartMap_toBase (i : V ⟶ U) : chartMap i ≫ toBase U = toBase V :=
  SFT.Hom.ext (congrArg (fun g => g.left) i.w)


abbrev chartSite (s : (Sp K).pt ℂ) (X : SchFT K) : Site :=
  OverSite etaleChartProperty (fun _ : PUnit.{2} => Over.mk s.hom) (overSpectrum X)

abbrev basePoint (x : X.pt s) : (chartSite s X).pt :=
  ⟨.unit, Over.homMk x.val.hom (congrArg Scheme.pt.hom x.property)⟩

abbrev PointLift (x : X.pt s) (U : Chart X) := (chartSite s X).ptOver U (basePoint x)

variable {x : X.pt s}

abbrev liftedPoint (y : PointLift x U) : (scheme U).pt s :=
  ⟨⟨y.hom.left⟩, Scheme.pt.ext (Over.w y.hom)⟩

lemma toBase_liftedPoint (y : PointLift x U) : (toBase U).pt (liftedPoint y) = x :=
  Subtype.ext (Scheme.pt.ext (congrArg (fun g => g.left) y.fac))

def pointLift (y : (scheme U).pt s) (e : (toBase U).pt y = x) : PointLift x U where
  hom := Over.homMk _ (congrArg Scheme.pt.hom y.property)
  fac := Over.OverMorphism.ext (congrArg (fun z => z.val.hom) e)

lemma liftedPoint_injective : Function.Injective (liftedPoint (x := x) (U := U)) :=
  fun _ _ h => OverPoint.Lift.ext (Over.OverMorphism.ext (congrArg (fun z => z.val.hom) h))

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.LocalChart
