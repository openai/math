module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Patterns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.TagTensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Mobile
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Records.TagNull

/-! # Reading tensor patterns on an ordinary chart -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel

open Analysis.Langlands

open Sites Forms Filter CategoryTheory

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n} {m : Metering K}
variable {D : Display k} {X : D.Test} {F : Panel K b X.base.unop}
variable {U : Deco.Family D} {h : K.V n →ₗ[ℝ] Γₘ U.O}

/-- Harmonic input represented by tags. -/
def Represents (X : D.Test) (F : Panel K b X.base.unop) (m : Metering K)
    (h : K.V n →ₗ[ℝ] Γₘ U.O) : Prop :=
  ∀ v, F.Says (m.marking b) Symbol.realize (U.atO h X v) v

variable [HaveOmega k]

theorem fold_zero (rates : F.Rates (m.marking b) (U.dec X))
    {y} (hy : F.Records (m.marking b) Symbol.realize 0 y) :
    ∀ᶠ r in F.folds (U.dec X), r.hom.tmap ((U.dec X).tsq y) = 0 := by
  obtain ⟨N,c,s,x,he,hp,ht,h⟩ := hy.null rates
  filter_upwards [h] with r ⟨b,hb,hb'⟩
  rw [r.hom.tmap_tsq]
  refine Deco.tsq_zero hb (fun j => ?_) ht
  rw [he, map_sum]

  refine Deco.PaidSq.sum (fun i _ => ?_)
  rw [map_smul, Square.map_sq, LinearMap.restrictScalars_apply, r.hom.omap_symbol]
  exact .sq _ (hp ..) (hb' j i)

namespace Represents

variable (hh : F.Represents X m h) (rates : F.Rates (m.marking b) (U.dec X))
include hh rates

omit [HaveOmega k] hh rates in
private theorem held (r : F.Fold (U.dec X)) (f : X ⟶ X)
    (he : (baseMap f).unop = r.pull) (s : Γₘ U.tPaper) :
    r.hom.tmap (s.app X) = s.app X := by
  have : r.hom.tmap = (U.hom f).tmap := by congr; exact he.symm
  rw [this]
  exact s.natural f

theorem hasPatterns (mob : Mobile X F m (U.dec X)) (reach : ∀ Y, Nonempty (Y ⟶ X)) :
    U.HasPatterns h := by
  apply (PSquare.exists_reads_iff _).mpr
  intro a ha
  obtain ⟨r,f,_,hr,he,_⟩ := mob.pick (fold_zero rates (records_via hh ha))
  change r.hom.tmap ((U.paper h a).app X) = 0 at hr
  rw [held r f he] at hr
  refine Γₘ.ext (fun Y => ?_)
  obtain ⟨g⟩ := reach Y
  rw [← (U.paper h a).natural g, hr, map_zero, Γₘ.zero_app]

theorem fold_pattern (p : U.HasPatterns h) {t y}
    (hy : F.Records (m.marking b) Symbol.realize t y) :
    ∀ᶠ r in F.folds (U.dec X),
      r.hom.tmap ((U.dec X).tsq y) = r.hom.tmap ((U.pattern h t).app X) := by
  obtain ⟨a,ha⟩ := PSquare.exists_via t
  filter_upwards [fold_zero rates (hy.diff (records_via hh ha))] with r hr
  rw [map_sub, map_sub, sub_eq_zero] at hr
  rw [hr, p.via ha]
  rfl

theorem fold_raw (s : F.HasSimple (U.dec X)) (p : U.HasPatterns h)
    (x : ℕ → K.TRaw b) {t} (hx : Tendsto (fun j => (m.marking b).mark (x j))
      atTop (nhds ((m.marking b).goal t))) :
    ∀ᶠ r in F.folds (U.dec X),
      r.hom.tmap ((U.dec X).tsq (fun j => s.inscribe Symbol.realize (x j))) =
        r.hom.tmap ((U.pattern h t).app X) :=
  hh.fold_pattern rates p (s.records Symbol.realize x hx)

end Represents
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
