module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Frame.Cohomology
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Base.Properties
public import OAI.NumberTheory.Transcendence.Geo.Cx.BCSum
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MV

/-!
# Statements: base change and Nisnevich excision for enhanced de Rham

See `DeRhamBaseChange` and `DeRhamExcision`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

open CategoryTheory AlgebraicGeometry

variable {O O' O'' K K' K'' : Type}
  [CommRing O] [CommRing O'] [CommRing O'']
  [CommRing K] [CommRing K'] [CommRing K'']
  (F : Frame O K) {G : Frame O' K'} {H : Frame O'' K''}
  {σ : O →+* O'} {μ : K →+* K'} {σ' : O' →+* O''} {μ' : K' →+* K''}

/-- Cohomology base change for enhanced de Rham. -/
def DeRhamBaseChange : Prop :=
  ∀ {O O' K K' : Type} [CommRing O] [CommRing O'] [CommRing K] [CommRing K']
    {F : Frame O K} {G : Frame O' K'} {σ μ} (c : F.Compatible G σ μ),
    F.Benign → G.Benign → μ.Flat → c.Stable →
    ∀ {X : SchFT O} {Y : SchFT O'} {f : Y.X ⟶ X.X}, ∀ h : IsPullback f Y.π X.π (Sp.map σ),
      (c.Dmap f h.w).HBC μ

/-- Nisnevich excision for enhanced de Rham. -/
def DeRhamExcision : Prop :=
  ∀ {O K : Type} [CommRing O] [CommRing K] {F : Frame O K}, F.Benign →
    ∀ {X Y Z U : SchFT O} {a : U ⟶ Z} {b : U ⟶ Y} {i : Z ⟶ X} {f : Y ⟶ X},
    IsNisExcision i.hom f.hom →
    IsPullback a.hom b.hom i.hom f.hom →
    Cx.IsCart (F.D.map i.op) (F.D.map f.op) (F.D.map a.op) (F.D.map b.op)

namespace Frame.Compatible

variable {F} (c : F.Compatible G σ μ)

attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

lemma Dbase_hbc (bc : DeRhamBaseChange) (hF : F.Benign) (hG : G.Benign) (hm : μ.Flat) (hc : c.Stable) :
    c.Dbase.HBC μ :=
  fun X => bc c hF hG hm hc (X.unop.cart (Sp.map σ)).pb

lemma Dchange_hbc {G : Frame O K'} (c : F.Compatible G (.id _) μ)
    (bc : DeRhamBaseChange) (hF : F.Benign) (hG : G.Benign) (hm : μ.Flat) (hc : c.Stable) :
    c.Dchange.HBC μ := by
  intro X
  have h : IsPullback (𝟙 X.unop.X) X.unop.π X.unop.π (Sp.map (.id O)) := by
    rw [Sp.map_id]
    exact IsPullback.of_horiz_isIso (by simp)
  exact bc c hF hG hm hc h

end Frame.Compatible

lemma Frame.ι_flat : F.ι.Flat := by
  let := F.ι.toAlgebra
  have : IsLocalization F.den K := F.loc
  exact IsLocalization.flat K F.den

lemma Frame.D_unloc_hbc (s : Stability) (bc : DeRhamBaseChange) (hF : F.Benign) :
    F.ofUnloc.Dchange.HBC F.ι :=
  F.ofUnloc.Dchange_hbc bc hF.unloc hF F.ι_flat (s.ofUnloc hF)

namespace Base.Map

attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

lemma Dbase_hbc {B B' : Base} (f : B.Map B') (s : Stability) (bc : DeRhamBaseChange) :
    f.compatible.Dbase.HBC f.onK :=
  f.compatible.Dbase_hbc bc B.benign B'.benign (by
    let := f.onK.toAlgebra
    exact inferInstanceAs (Module.Flat B.K B'.K)) (f.stable s)

end Base.Map
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
