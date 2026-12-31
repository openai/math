module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Ore.Quartz
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Filament
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Horizontal assay law -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG Lab _root_.Filter Supply PIT Emission XP
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false


variable [CastLaw] [CanvasLaw] [Service]
  [MonocleAPI] [OpenWater] [HarborCore]

/-- Quartz: the stone polynomial run at an all-horizontal label
computes the price wherever live. Thus its real part is a continuous
extension to all widths. -/
theorem oreProof : OreLaw where
  grant { _ I K _ T x t U F a m b s } hb y := by
    obtain ⟨w,eq,hw⟩ := ordinary_seed hb 0
    rw [map_zero] at eq
    let poly := Ore.stone t U F a m .finite w y
    let facets := fun u : Qty => rc (qr ((XP.head F a).label u 0))
    let price := fun u => (MvPolynomial.eval (facets u) poly).re
    refine ⟨Ore.assay hb price ?_ ?_⟩
    · refine Complex.continuous_re.comp
        ((MvPolynomial.continuous_eval poly).comp (f := facets) (continuous_pi fun i => ?_))
      cases i with
      | none =>
        change Continuous fun _ : Qty => (((0 : ℚ) : ℝ) : ℂ)
        exact continuous_const
      | some i =>
        exact Complex.continuous_ofReal.comp (Rat.continuous_coe_real.comp
          (continuous_apply (A := fun _ : Col => ℚ) i.val))
    · intro u live
      obtain ⟨spot,_,rate⟩ := hb.choose_spec.lit.pledge.quotes u
      obtain ⟨p,lab,one,-⟩ := filament hb.choose_spec.age (F.pack u)

      have us : p.pkt.val.tag.width = u :=
        p.pkt.2.approaches.supports.extend_pack.symm.trans
          ((congrArg F.extend lab).trans live.white.supports.extend_pack)
      have width : (port U F m w p.pkt).tag.width = u := by
        refine (Playbill.plate_width ..).trans ?_
        change w.1.val.width + p.pkt.val.tag.width = u
        rw [eq, us, zero_add]
      have quote := rate y live
      suffices price u = spot y by rwa [this]
      rw [← width] at live quote
      have run := Ore.quartz hb .finite hw one live quote
      change MvPolynomial.eval (facets p.pkt.val.tag.width) poly = _ at run
      rw [us] at run
      exact (congrArg Complex.re run).trans (Complex.ofReal_re _)

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
