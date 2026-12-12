module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MetricDomination
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LocalMetricEquivalence
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BondDomination
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Packing
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus

/-!
# Beach

MetricDominationLaws uses CompatibleLocalPrices (hyp on the intermediate cover). Thus
admissibility in Beach; conclude by constant approximation.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy
open scoped UpperHalfPlane

universe u

theorem MetricDominationLaws.of_prerequisites [Hull] [Hoist] [Keel] [CompatibleLocalPrices] : MetricDominationLaws.{u} where
  foreshore {S U} _ _ _ _ _ _ {q g} hq hg {p} r := by
    -- As in the DepositProof Outlay setup, with Hull supplying q's lift
    have := Hull.simply_plane .hyp
    obtain ⟨a, _, ra, ha, e, _⟩ := Hull.factor_universal
      (Hull.model_reg hq.toModel) hq.hol r.b_reg r.b_hol
    have fleet : Fleet .hyp a :=
      ⟨⟨ha,ra.cover,ra.surj⟩, ⟨r.cap⟩, nofun⟩
    obtain ⟨h,hh⟩ := Keel.gown fleet.toModel
    have pull := Keel.fits_comp fleet.toModel hh hg r.b_hol (funext e)
    have dom := CompatibleLocalPrices.dominates fleet hh r.cap
    refine ⟨⟨a,h,fleet,hh,pull,dom⟩, ?_⟩
    intro X _ F hf
    obtain ⟨k⟩ := nonempty_gown r.cap.X
    obtain ⟨C,_,le⟩ := dom k
    have := Hoist.cap_conn r.cap
    let := k.metricSpace
    obtain ⟨L,hl⟩ := k.wears.tame.lip_iff.mp hf
    have hF : ∀ x, h.LipAt (F ∘ r.cap.ι) x (L * C) := by
      refine ConformalMetric.lipschitz_iff.mpr (fun x y => ?_)
      rw [mul_assoc]
      exact (hl.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (le x y) L.2)
    refine ⟨L * C, fun x => ?_⟩
    have pre := ((pull.tension r.b_hol r.b_reg.cover.isLocalHomeomorph).mpr (hF _)).pre
      (r.q_reg.cover.continuous.continuousAt (x := x))
    rw [show r.b ∘ r.q = p from funext r.comm] at pre
    exact pre

theorem Beach.of_prerequisites [MetricDominationLaws.{u}] [Nets.{u}] : Beach.{u} where
  reaches {S U} _ _ _ _ _ _ _ _ {p g X} _ _ _ _ {ρ B f} hc hB h hf r F hF he := by
    have := hc.reg.base_connected
    have e : F ∘ r.cap.ι ∘ r.q = f := funext he
    have hadm : Admissible g ρ f := by
      rcases hc.world with hsc | ⟨_,hq,hg⟩
      · refine (admissible_compact hc.reg hc.hol).mpr ⟨hf, ?_⟩
        rw [← e]
        exact (hF.comp_hol r.cap.hol).comp_hol r.q_hol
      · obtain ⟨K,hK⟩ := (MetricDominationLaws.foreshore hq hg r).2 F hF
        obtain ⟨d,hd⟩ := Depth.exists_ge g K
        rw [e] at hK
        exact ⟨hf,d,fun x => (hK x).mono (hd _)⟩
    have ha : r.Approx g f (fun _ => F) :=
      ⟨fun _ => hF, hadm.span.imp fun _ k _ => e.symm ▸ k,
        fun _ _ => .of_forall fun _ x _ => he x⟩
    exact ⟨hadm, tendsto_nhds_unique tendsto_const_nhds (Nets.land hc hB h hadm ha).tendsto⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
