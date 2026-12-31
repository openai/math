module

public import OAI.NumberTheory.Langlands.OC.Local
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.PlacesBoxBound
public import OAI.NumberTheory.Langlands.Place.Map
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf.ResShow
public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.OC.LocalProof
import OAI.NumberTheory.Langlands.OC.Realization.Rendered
import OAI.NumberTheory.Langlands.OC.BudgetApprox
import OAI.NumberTheory.Langlands.OC.Mat.BudgetMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LComplete

/-!
Restriction of local matrices.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace Mat

variable {s : Scale} {X Y : Space s}
  {K L : Type} [NormedField K] [NormedField L]

theorem atMost_iso (f : K →+* L) (hn : ∀ x, ‖f x‖ = ‖x‖) (M : Mat X Y K) (t) :
    (M.map f).AtMost t ↔ M.AtMost t := by
  unfold AtMost
  simp only [show ∀ i j k, ‖(M.map f) i j k‖ = ‖M i j k‖ from fun _ _ _ => hn _]

theorem tame_iso (f : K →+* L) (hn : ∀ x, ‖f x‖ = ‖x‖) (M : Mat X Y K) :
    (M.map f).Tame ↔ M.Tame := by
  constructor
  · rintro ⟨g,t,p⟩
    exact ⟨g, t, (atMost_iso f hn ..).mp p⟩
  · rintro ⟨g,t,p⟩
    exact ⟨g, t, (atMost_iso f hn ..).mpr p⟩

end Mat

namespace Realization

variable [PathAPI] [AdeleBoxBound]
  {s : Scale} {B : Base} [B.Regular] [B.R.Grouping]
  (r : Realization s B)
  {F E : LField} (h : F ≤ E)
  {v : Place F} [(B.place F v).Central]
  {w : Place E} [(B.place E w).Central]

theorem resL_loc (hw : w.restrict (LField.incl h) = v)
    (A C : Wire s) {M : Mat A.space C.space v.Comp} (p : M.Tame) :
    (B.place F v).resL (B.place E w) (r.loc v A C M) =
      r.loc w A C (M.map (Place.map _ hw)) := by
  have sec : (B.place E w).SectorOf (B.place F v) := hw ▸ B.subsector h w
  apply sub_eq_zero.mp
  apply Arith.Place.eq_zero_of_hasBound
  intro t
  obtain ⟨_,k⟩ := p.bound
  obtain ⟨x,_,b,_,e⟩ := Mat.approx_one p.grade v k t
  have e' := e.neg
  rw [neg_sub] at e'
  have est := sec.hasBound_resL (r.loc_spec v A C p x b.admissible t e')
  have q := (Mat.tame_iso _ (Place.norm_map _ hw) M).mpr p
  have e'' := (Mat.atMost_iso _ (Place.norm_map _ hw) ..).mpr e'
  rw [show (M - x.atPlace v).map (Place.map _ hw) =
    M.map (Place.map _ hw) - (x.map (LField.incl h)).atPlace w from
      Mat.ext fun i j k =>
        (map_sub (Place.map _ hw) _ _).trans
          (congrArg (_ - ·) (Place.map_algebraMap _ hw (x i j k)))] at e''
  have est' := r.loc_spec w A C q _ (b.admissible.map _) t e''
  rw [r.full.incl h b.admissible] at est'
  have law {X Y : B.R.B} (f g : Mor ((B.place F v).atL X) ((B.place F v).atL Y)) :
      (B.place F v).resL (B.place E w) (f-g) =
        (B.place F v).resL (B.place E w) f - (B.place F v).resL (B.place E w) g :=
    sec.resLFun.map_sub f g
  rw [law, sec.resL_showArrow (r.visible v (A := A) (C := C) b.admissible)] at est
  simpa only [neg_sub, sub_add_sub_cancel] using est.add est'.neg

end Realization

end OAI.NumberTheory.Langlands.OC
