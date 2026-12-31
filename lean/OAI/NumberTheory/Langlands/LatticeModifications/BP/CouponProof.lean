module

public import OAI.NumberTheory.Langlands.LatticeModifications.BP.CouponLaw.Loom
import OAI.NumberTheory.Langlands.LatticeModifications.PaymentPoints
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.SaleTriangle
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Pulling back credits along simultaneous venue changes

Assume agreement of routes around the square, intertwining of generators,
and a uniform funds condition, as in `CouponLaw`. We chase the square:

* Start with the paid charge across one diagonal from the target bare wage.
* That charge issues the same wage along either path (composition of
  tenders on one path; leg comparison on the other).
* The one-step pullback of the paid charge to the smaller paid venue
  itself meets the required budget and differential prescription there.

Only the `some writer` variant, as requested by `CouponLaw`; no claim
comparing the twins datum.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP

open CategoryTheory DG Lab

theorem coupon_from_payment [BookLaw] [Price.InitialAPI] [SealLaw] : CouponLaw where
  pull := by
    intro ι κ ι' κ' _ L M L' M' A B m p p' X Y ok ok' a b square f F bare paid
      e bg pg k k' funds w y credit
    obtain ⟨q, charge, budget, issue, record⟩ := credit
    have := ok.staffed.finite
    have kB := ok'.staffed.license bare.safe
    have leg : X.V.Leg Y.V L p (p'.comp a) F 1 := by
      rw [← square]
      intro _ hz
      exact paid.quotes (ok.license.safe.maps_closed hz)
    have budget := funds q budget
    refine ⟨F.collect 1 q, charge.collect _ _, budget.collect_quotes leg.base, ?_, ?_⟩
    · have good : Y.V.Through (p' (a L.base)) q := ⟨charge, _, budget⟩
      apply (ok.ready.tender_leg ok.license (ok'.license.comp kB) leg good).mpr
      have direct : A.Points m (B.sec m) a ((B.gen m).pre e) 1 f := ⟨bare, bg⟩
      have via := direct.tender ok.staffed kB (issue.through_at ok'.staffed ok'.license
        (kB.safe.maps_closed (L.tube_subset_ctube L.base_mem)) good)
      rw [DMap.collect_one] at via
      exact ((ok.ready.tender_pre kB ok'.license e good issue).mp via).of_iso pg.some.symm
    · intro x
      rw [DMap.collect_apply, inv_one, one_smul, record _,
          paid.leg.writer ok.license.toStaffed (ok'.license.toStaffed.license paid.safe), one_smul]

end OAI.NumberTheory.Langlands.LatticeModifications.BP
