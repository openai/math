module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Platform
import OAI.NumberTheory.Langlands.FundamentalCurve.Carriage.Ticket.FieldSchedule
import OAI.NumberTheory.Langlands.ArtinImage
import OAI.NumberTheory.Langlands.FundamentalCurve.ArtinKF
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.LFieldNormal

/-! Assemble field-level assertions. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Tower Level GalCompact

variable [HaveStabCompat] {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
    {W : WireClass B.R} {U : B.R.wires.Sub}

namespace Carriage.Schedule

variable {D : Carriage T W U} (l : D.Schedule) (E : GField)
    (k : D.H = (KF T.K E.base).toSubgroup)
include l k

theorem sees (x : PlacePt T.K) (z : T.Z) :
    D.act z (D.dispatch x) = D.dispatch x ↔
      x.SeesArtin E z.1 (artin T.K E z.2) := by
  rw [kf_GField] at k
  rw [dispatch, l.stab (by rw [k]; infer_instance), k]
  constructor
  · rintro ⟨g,hg : artin T.K E _ = _,e⟩
    exact ⟨(1,g)*z, CompactPt.point_injective e, one_mul _, by
      rw [Prod.snd_mul, map_mul]; exact (congrArg (· * _) hg).trans (one_mul _)⟩
  · rintro ⟨u,hu,e,a⟩
    have f : ((1,u.2*z.2⁻¹) : T.Z)*z = u :=
      Prod.ext ((one_mul _).trans e.symm) (inv_mul_cancel_right _ _)
    refine ⟨u.2*z.2⁻¹,?_,?_⟩
    · change artin T.K E _ = _
      rw [map_mul, map_inv, a, mul_inv_cancel]
    · rw [f]
      exact congrArg CompactPt.point hu

theorem artinSchedule : D.ArtinSchedule E where
  finite := by
    rintro v _ ⟨x,hx,rfl⟩ z
    exact (l.sees E k x z).trans (PlacePt.seesArtin_finite hx ..)
  infinite := by
    rintro v _ ⟨x,hx,rfl⟩
    obtain ⟨c,h,a⟩ := PlacePt.seesArtin_infinite (E := E) hx
    exact ⟨_, h, fun z => (l.sees E k x z).trans (a ..)⟩

end Carriage.Schedule

variable (T)

public theorem assemblePlatform [HaveTimetable] [ArtinLevelAPI] : Platform T := by
  have l := HaveTimetable.timetable T
  have r (E : GField) : HasRoutes T (B.artin E) (artin T.K E) :=
    HaveRails.routes (ArtinLevelAPI.level B E) (T.proj_artin E)
  exact {
    toTimetable := l
    fieldSchedule := fun _ d => (l.schedule d).toTicket.fieldSchedule
    artinSchedule := fun E d => (l.schedule d).artinSchedule E
    rational := by
      let p := r ⊥
      obtain ⟨D,-,d⟩ := p.lie p.boards
      exact (l.schedule d).scalar
    rational_top := top_unique fun _ _ => KF.rational_mem ..
    overfield F := ⟨_, F.le_normal⟩
    fixed F E h _ b := by rw [kf_comap T.K F E h]; exact (r E).fixed b _
    artin_level E := ⟨ArtinLevelAPI.level B E, T.proj_artin E⟩
    artin_ker := kf_GField T.K
    artin E _ b := by rw [kf_GField]; exact (r E).lie b
  }

end OAI.NumberTheory.Langlands.FundamentalCurve
