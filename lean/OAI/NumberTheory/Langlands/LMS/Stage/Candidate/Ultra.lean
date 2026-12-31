module

public import OAI.NumberTheory.Langlands.LMS.Stage.Ultra.Site
public import OAI.NumberTheory.Langlands.LMS.Data
public import OAI.NumberTheory.Langlands.Row.Limit.RegLimit
public import OAI.NumberTheory.Langlands.Rack.LimitAPI
public import OAI.NumberTheory.Langlands.Row.LimitTheory.RowLimitAPI
import OAI.NumberTheory.Langlands.LMS.Stage.ExtensionJump
import OAI.NumberTheory.Langlands.LMS.LimitGauge
import OAI.NumberTheory.Langlands.LMS.Gauges
import OAI.NumberTheory.Langlands.LMS.LimitBasic
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Limits of candidates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage.Candidate
open EN Filter Topology

variable {V : Type} {n : V → ℝ} {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n}
  {I : Type} {u : Ultrafilter I} {ks : I → Candidate S} {k : Candidate S}

structure UL (u : Ultrafilter I) (ks : I → Candidate S) (k : Candidate S) where
  R : Row.Limit u (fun i => (ks i).D) k.D
  full : R.Full
  track : R.RegFixed (fun i => (ks i).reg) k.reg
  L : Ultra R (fun i => (ks i).T) k.T
  seed (p) {A} {x : S.sys p A} (hx : (S.sys p).Centered x) :
    ((L.site p).row (track.row A)).Strong (fun i => (ks i).j.map p x) (k.j.map p x)

theorem exists_ul [Row.LimitTheory.{0}] [HaveUltra.{0,0}] [DyadicKMAPI.{0}] [Rack.LimitAPI]
    (u : Ultrafilter I) [(UFrame.mk u).CI] (ks : I → Candidate S) :
    ∃ k, Nonempty (UL u ks k) := by
  obtain ⟨D, _, _, R, hR, -⟩ := Row.LimitTheory.exists_full u (fun i => (ks i).D)
  obtain ⟨T, ⟨L⟩⟩ := HaveUltra.exists_ultra u R (fun i => (ks i).T)
  obtain ⟨F, hF⟩ := hR.regFixed (fun i => (ks i).reg)
  have get (p : RefSite V) (A) (x : S.sys p A) :
      ∃ y, (S.sys p).Centered x →
        ((L.site p).row (hF.row A)).Strong (fun i => (ks i).j.map p x) y := by
    by_cases hx : (S.sys p).Centered x
    · obtain ⟨g, hg⟩ := hx.fits
      have ht := Gauge.tame (u := u) (.of_forall fun i => (ks i).adm.fits p hx hg)
      obtain ⟨y, hy⟩ := (((L.site p).row (hF.row A)).rep_iff _).mpr ht.bounded
      exact ⟨y, fun _ => ⟨hy, ht⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose m hm using get
  let j : Jump S T :=
    { reg := F
      map p := m p _
      centered p _ _ hx := (L.site p).centered (hm p _ _ hx).rep
        (.of_forall fun i => (ks i).j.centered p hx)
      map_zero p A := by
        apply (hm p _ _ ((S.sys p).centered_zero A)).rep.unique
        exact ((L.site p).row _).rep_zero.congr (.of_forall fun i => ((ks i).j.map_zero p A).symm)
      dist_map p _ _ _ hx hy := tendsto_nhds_unique
        ((hm p _ _ hx).tendsto_dist (hm p _ _ hy))
        (tendsto_const_nhds.congr fun i => ((ks i).j.dist_map p hx hy).symm)
      map_act p _ _ e _ hx := by
        apply (hm p _ _ (hx.act e)).rep.unique
        exact ((L.site p).rep_act _ (hm p _ _ hx).rep _ _ (hF.iso_map e)).congr
          (.of_forall fun i => ((ks i).j.map_act p e hx).symm)
      map_mul p _ _ _ _ hx hy := by
        apply (hm p _ _ (hx.mul hy)).rep.unique
        exact ((L.site p).rep_act _ ((L.site p).rep_mul (hm p _ _ hx).rep
          (hm p _ _ hy).rep) _ _ (hF.mulIso _ _)).congr
          (.of_forall fun i => ((ks i).j.map_mul p hx hy).symm)
      map_sun p _ _ hx := by
        apply (hm p _ _ (((S.sun p).centered_iff _).mpr hx)).rep.unique
        exact (L.sun_rep p (hm .gen _ _ hx).rep).congr
          (.of_forall fun i => ((ks i).j.map_sun p hx).symm)
      d_le hx := EReal.neg_le_neg_iff.mp (L.h_le (hm .gen _ _ hx).rep
        (.of_forall fun i => (ks i).j.h_le hx)) }
  have adm : j.Admissible :=
    { preserves v := Rack.LimitAPI.preserves_vlimit (L.loc v) hF.row _
        (fun i => (ks i).adm.preserves v)
        (fun i _ _ _ hx hy => ((ks i).j.dist_map (.loc v) hx hy).le)
        (fun _ _ => j.centered (.loc v)) (fun _ _ hx => (hm (.loc v) _ _ hx).rep)
      fits p _ _ hx _ hg := (L.site p).fits (hm p _ _ hx).rep
        (.of_forall fun i => (ks i).adm.fits p hx hg) }
  exact ⟨⟨D, T, j, adm⟩, ⟨⟨R, hR, hF, L, fun p _ _ hx => hm p _ _ hx⟩⟩⟩

end OAI.NumberTheory.Langlands.LMS.Stage.Candidate
