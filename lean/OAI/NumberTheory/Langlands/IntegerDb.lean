module

public import OAI.NumberTheory.Langlands.DG.Db
public import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.ArithmeticGeometry.Langlands.IntegralSeed.IntegralPriced
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Db: integer coefficient and its heart

Integer price of the derived category built on a measured abelian category.
Extension principle into arbitrary hearts. Based on `Db.Law`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory
open scoped Ac

namespace Cuts

variable {C : TriCat.{0}} {p : ℝ} {A : Ac.{0}}

/-- Include an AF on a heart as a functor on objects to the ambient category. -/
@[expose, instance_reducible]
def into {P : Cuts C} (f : AF A (P.heart p)) : A ⥤ C where
  obj X := (f X).1
  map u := (f.map u).unheart
  map_id X := congrArg Mor.unheart (f.map_aid X)
  map_comp u v := congrArg Mor.unheart (f.map_seq u v)

instance into_additive {P : Cuts C} (f : AF A (P.heart p)) : (into f).Additive where
  map_add := congrArg Mor.unheart (f.map_add _ _)

variable {D : DG.DGCat.{0}} [DG.Stable D]
variable (P : Cuts D.triCat)

lemma noNeg_heart (X Y : P.heart p) : D.NoNeg X.1 Y.1 := by
  rw [D.noNeg_shift]
  intro n hn
  have h : P.Low p (D.triCat.shift Y.1 n) :=
    P.low_mono ((P.low_shift_int n).mpr Y.2.2)
      (by
        have : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        linarith)
  exact ⟨fun f g => (P.orth X.2.1 h f).trans (P.orth X.2.1 h g).symm⟩

end Cuts

namespace DG.Db

open ArithmeticGeometry.Langlands

section

variable [Law] {A : Ac.{0}} [QLinear A] [Abel A]
    {D : DGCat.{0}} [Stable D] {P : Cuts D.triCat} {p : ℝ}

/-- Realization in an arbitrary heart. -/
theorem realize {f : AF A (P.heart p)} (h : f.Exact) :
    ∃ F : Enh (Db A) D, up A ⋙ F.h = Cuts.into f :=
  @Law.extend _ A _ _ D _ _ (Cuts.into_additive f)
    ⟨fun X Y => P.noNeg_heart (f X) (f Y), fun e => Cuts.shortExact_iff.mp (h e)⟩

/-- Full faithfulness if maps in positive degrees can be effaced by
epimorphisms from the source heart. -/
theorem ff_realize {f : AF A (P.heart p)} (full : f.Full) (faithful : f.Faithful)
    (eff : Effaces (D := D) (Cuts.into f)) {F : Enh (Db A) D}
    (e : up A ⋙ F.h = Cuts.into f) : F.h.Full ∧ F.h.Faithful := by
  apply ff
  · rw [e]
    exact ⟨fun {X Y} g => full (X := X) (Y := Y) g⟩
  · rw [e]
    exact ⟨fun t => faithful t⟩
  · rw [e]
    exact fun X Y => P.noNeg_heart (f X) (f Y)
  · rw [e]
    exact eff

end

variable [Law] (A : Ac.{0}) [QLinear A] [Abel A] [Measured A]

/-- Integer price on the derived category. -/
def price : Price (Db A).triCat :=
  (seed A).priced.choose

theorem priced : IntegralSeed.Priced (embed A) (price A) :=
  (seed A).priced.choose_spec

theorem integral : (price A).IsIntegral := (priced A).integral

theorem lands (X : A) :
    (price A).Ioc (-1/2) (-1/2 + 1) ((up A).obj X) :=
  (priced A).lands X

theorem up_Z (X : A) : (price A).Z ((up A).obj X) = len A X :=
  (priced A).charge X

@[expose, instance_reducible]
def unit : AF A ((price A).heart (-1/2)) where
  obj X := ⟨_, lands A X⟩
  map f := .heart ((up A).map f.cat)
  map_aid X := (up A).map_id X
  map_seq f g := (up A).map_comp f.cat g.cat
  map_add f g := (up A).map_add (f := f.cat) (g := g.cat)

theorem into_unit : Cuts.into (unit A) = up A := rfl

theorem unit_equiv : (unit A).IsEquiv := (priced A).equiv

theorem unit_exact : (unit A).Exact :=
  fun _ _ _ _ _ e => Cuts.shortExact_iff.mpr ((seed A).short e)

theorem up_mass (X : A) : (price A).mass ((up A).obj X) = len A X :=
  Complex.ofReal_injective (((integral A).Z_iHeart (unit A X)).symm.trans (up_Z A X))

theorem unit_scales :
    letI := (integral A).iMeasured
    (unit A).Scales 1 :=
  letI := (integral A).iMeasured
  AF.scales_one_iff.mpr ⟨unit_exact A, fun X =>
    ((integral A).iMeasured_length _).trans (up_mass A X)⟩

end DG.Db
end OAI.NumberTheory.Langlands
