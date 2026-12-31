module

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Admission
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.SoldAt.Redeem

/-!
# Composing admissions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Theme.Show

open _root_.CategoryTheory DG Lab Supply

variable {I : Type} {S : Theme I} {U : UFrame I} {x : S.Show U}
variable {c : Seal.Mode} {F G H : Face} {m n k : S.Records} {r s : ℝ}

theorem admits_here (x : S.Show U) (c F n) : x.Admits c F F n := by
  unfold Admits
  rw [Face.route_self]
  exact Chart.admits _ (Route.enters_id _)

theorem Sale.admit (h : x.Sale c F m F n r) :
    x.Admission c F m F n r :=
  ⟨h,x.admits_here ..⟩

theorem Sale.face (h : x.Sale c F m G n r) : F ⊆ G :=
  h.includes.face

theorem Sale.license (h : x.Sale c F m G n r) :
    (x.venue c G n).License F.cone (F.route G) :=
  h.target.staffed.license (F.safe_route G)

variable [BookLaw] [SealLaw]

namespace Admission
variable (h : x.Admission c F m G n r)
include h

theorem points :
    (x.scene F m).Points c (x.venue c G n) (F.route G)
      (x.cast c F m G n) r (x.next c F m G n) :=
  h.soldAt.points h.source.ready h.source.staffed (h.target.ready.seated _) h.target.staffed h.admits

theorem gen : Nonempty
    (((x.scene F m).gen c).post (x.next c F m G n).h ≅
      ((x.scene G n).gen c).pre (h.includes.seeds F.plainHead.eff)) := by
  exact ⟨h.points.gen.some ≪≫ eqToIso (x.cast_eq c h.includes)⟩


theorem comp (j : x.Admission c G n H k s) (a : x.Admits c F H k) :
    x.next c F m G n ≫ x.next c G n H k = x.next c F m H k := by
  have p := h.points.post j.points.toPassport
  rw [F.route_comp G H h.toSale.face] at p
  symm
  refine h.source.ready.enter_eq
    (j.target.ready.seated _) h.source.staffed.bench j.target.staffed.bench a (p.of_iso ?_)
  rw [x.cast_eq _ h.includes]
  exact Graph.Rep.isoPre j.points.gen.some _ ≪≫ (j.target.cast_pre h.includes j.includes).some

omit h in
theorem at_here (h : x.Admission c F m F n r) :
    (x.scene F m).At c (x.venue c F n).P.price (x.cast c F m F n) r (x.next c F m F n) := by
  have p := h.points
  rw [Face.route_self] at p
  exact (Scene.Points.iff_at h.source.staffed.bench h.target.staffed.bench
    (Route.enters_id _)).mp p

end Admission
end Theme.Show

end OAI.NumberTheory.Langlands.LatticeModifications
