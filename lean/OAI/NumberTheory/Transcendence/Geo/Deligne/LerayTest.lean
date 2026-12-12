module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Test
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Dec
public import OAI.NumberTheory.Transcendence.Geo.Deligne.FilteredRG
public import OAI.NumberTheory.Transcendence.Geo.Topos.LerayDiagram
import OAI.NumberTheory.Transcendence.Geo.Topos.RpushExact

/-!
# The weight filtration model

For a morphism of diagrams of sites and coefficients on the source,
take the derived sections on the target with coefficients in derived
pushforward, filtered by truncation of that derived pushforward.
This is `Sites.Map.weights`. Décalage gives absolute weights; Leray
makes this a `FilTest` on sections over the source.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite


namespace OAI.NumberTheory.Transcendence
open Deligne Coeffs

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  CxSh.Arrow.god CxSh.Arrow.push Geom.pushCx

variable {J : Type*} [Category* J]

namespace Sites.Map
variable {S : Sites J} {T : Sites J}
  (f : S.Map T) (A : Coeffs S)

/-- Weight-filtered complex before décalage. -/
@[implicit_reducible]
def weights : WDiag Jᵒᵖ :=
  Rfil (WFil.trunc (f.Rpush A))

@[implicit_reducible]
def weightTest : FilTest A.Rsections where
  target := (f.weights A).tot
  level := (f.weights A).dec.W
  via := f.leray A
  inc := (f.weights A).dec.inc

lemma weightTest_increasing : (f.weightTest A).Increasing :=
  fun w => ⟨_, (f.weights A).dec.inc_up w⟩

lemma weightTest_qiso (h : ∀ i, (A.obj i).BoundedBelow) : (f.weightTest A).via.Qiso :=
  f.leray_qiso A h

lemma weights_positive (h : ∀ i, (A.obj i).IsGE 0) : (f.weights A).Positive :=
  Rfil_positive (W := WFil.trunc (f.Rpush A))
    (fun i => CxSh.WFil.positive_trunc ((h i).Rpush (f.app i)))

end Sites.Map

private lemma maps_weight_aux {S : Sites J} {T : Sites J} {A : Coeffs S} {B : Coeffs T}
    (u : A.Arrow B) (m : ℤ) (i : Jᵒᵖ) (n : ℤ) (x) :
    (u.rg.app i).f n ((((A.truncLE m).ι.rg).app i).f n x) ∈
      Set.range ((((B.truncLE m).ι.rg).app i).f n) := by
  have e : (B.truncLE m).ι.rg.comp (u.restrict (truncLE.mapsTo u m)).rg =
      u.rg.comp (A.truncLE m).ι.rg := by
    rw [← Coeffs.Hom.rg_arrow, ← Coeffs.Hom.rg_arrow, ← Arrow.rg_comp, ← Arrow.rg_comp,
      Arrow.ι_restrict]
  exact ⟨_,congrArg (fun a => (a.app i).f n x) e⟩

namespace Coeffs.Arrow

variable {S : Sites J} {T : Sites J} {A : Coeffs S}
  {J' : Type*} [Category* J'] {S' : Sites J'} {T' : Sites J'} {B : Coeffs S'}
attribute [local irreducible] Geom.leray

private lemma mapWeight (F : J ⥤ J') (p : A.Arrow (B.pre F)) (w : ℤ) :
    ∃ q : Cx.NatX ((Coeffs.Rfil (WFil.trunc A)).dec.W w)
        (F.op ⋙ (Coeffs.Rfil (WFil.trunc B)).dec.W w),
      p.rg.comp ((Coeffs.Rfil (WFil.trunc A)).dec.inc w) =
        (((Coeffs.Rfil (WFil.trunc B)).dec.inc w).whisker F.op).comp q := by
  obtain ⟨q,e⟩ := (Coeffs.Rfil (WFil.trunc A)).map_dec_over (Coeffs.Rfil (WFil.trunc B)) F.op p.rg
    (maps_weight_aux p) w
  exact ⟨q,e.symm⟩

lemma weightTest_maps_over (F : J ⥤ J')
    (u : A.Arrow (B.pre F)) (f : S.Map T) (g : S'.Map T')
    (v : (T'.pre F).Map T) (h : v.comp (g.pre F) = f.comp u.base) :
    (f.weightTest A).Maps ((g.weightTest B).pre F.op) u.rg := by

  let p : (f.Rpush A).Arrow ((g.Rpush B).pre F) := u.Rpush f (g.pre F) v h
  exact ⟨p.rg, u.leray h, mapWeight F p⟩

lemma weightTest_maps {S' : Sites J} {T' : Sites J} {B : Coeffs S'}
    (u : A.Arrow B) (f : S.Map T) (g : S'.Map T')
    (v : T'.Map T) (h : v.comp g = f.comp u.base) :
    (f.weightTest A).Maps (g.weightTest B) u.rg :=
  weightTest_maps_over (B := B) (𝟭 J) u f g v h

end Coeffs.Arrow

lemma Coeffs.Hom.weightTest_maps {S : Sites J} {T : Sites J} {A B : Coeffs S}
    (u : A.Hom B) (f : S.Map T) :
    (f.weightTest A).Maps (f.weightTest B) u.rg := by
  rw [← rg_arrow]
  exact u.arrow.weightTest_maps f f (.id _) ((Sites.Map.id_comp _).trans
    (Sites.Map.comp_id _).symm)

/-! ## Weights via compactification -/

namespace Deligne

open AlgebraicGeometry SnPair

attribute [local implicit_reducible]
  barF openF SnPair.baseChangeFunctor SFT.baseChangeFunctor

variable {K L : Type} [Field K] [Field L]
  {S : Sites (SchFT K)}

/-- Natural open immersion for good pairs. -/
def snOpen (S : Scheme.{0}) : openF S ⟶ barF S where
  app X := X.j
  naturality _ _ f := f.comm

@[implicit_reducible]
def snWeights (A : Coeffs S) : WDiag (SNC K)ᵒᵖ :=
  (S.preMap (snOpen _)).weights (A.pre (openF _))

@[implicit_reducible]
def snTest (A : Coeffs S) : FilTest (restrictBasis A.Rsections) :=
  (S.preMap (snOpen _)).weightTest (A.pre (openF _))

lemma snTest_increasing (A : Coeffs S) : (snTest A).Increasing :=
  Sites.Map.weightTest_increasing _ _

lemma snWeights_positive (A : Coeffs S) (h : ∀ X : SNC K, (A.obj X.U).IsGE 0) :
    (snWeights A).Positive :=
  Sites.Map.weights_positive _ _ h

lemma snTest_qiso (A : Coeffs S) (h : ∀ X : SNC K, (A.obj X.U).BoundedBelow) :
    (snTest A).via.Qiso :=
  Sites.Map.weightTest_qiso _ _ h

lemma snTest_maps {T : Sites (SchFT K)} {A : Coeffs S} {B : Coeffs T}
    (a : A.Arrow B) :
    (snTest A).Maps (snTest B) (restrictMap a.rg) :=
  (a.pre (openF _)).weightTest_maps
    (S.preMap (snOpen _)) (T.preMap (snOpen _)) (a.base.pre (barF _))
    (Sites.Map.ext (funext fun X => (a.base.naturality X.j).symm))

lemma snTest_maps_hom {A B : Coeffs S} (a : A.Hom B) :
    (snTest A).Maps (snTest B) (restrictMap a.rg) :=
  (a.pre (openF _)).weightTest_maps (S.preMap (snOpen _))

lemma snTest_maps_over (σ : K →+* L)
    {T : Sites (SchFT L)} {A : Coeffs S} {B : Coeffs T}
    (a : A.Arrow (B.pre (SFT.baseChangeFunctor (Sp.map σ)))) :
    (snTest A).Maps ((snTest B).pre (SnPair.baseChangeFunctor (Sp.map σ)).op)
      (restrictOver (σ := σ) a.rg) :=
  Coeffs.Arrow.weightTest_maps_over (B := B.pre (openF _))
    (SnPair.baseChangeFunctor (Sp.map σ)) (a.pre (openF _))
    (S.preMap (snOpen _)) (T.preMap (snOpen _)) (a.base.pre (barF _))
    (Sites.Map.ext (funext fun X => (a.base.naturality X.j).symm))

end Deligne

end OAI.NumberTheory.Transcendence
