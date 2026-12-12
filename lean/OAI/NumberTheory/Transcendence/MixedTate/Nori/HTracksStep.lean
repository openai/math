module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.JacInputs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchPol
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchPure
import OAI.NumberTheory.Transcendence.MixedTate.Nori.HodgeAPI
import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual
import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization

/-! # Homology of smooth projectives has abelian type -/

public section
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups Cell MumfordTate

variable [ArchTateTheory] [HodgePolar] [Geo.Mixed]

lemma avType_hOne {n : Type} [DecidableEq n] [Fintype n]
    {X : SchFT qbar} [Smooth X.π] [IsProjective X.π]
    (r : (single X).Frames qbarMap 1 n) : AVType (HOne qbarHodgeGauge r) := by
  rw [HOne, ← NSys.hodge, r.hodge_dual_nsys]
  have m := (r.hsys_hasMHS .val).isMHS
  refine ⟨m.dual, (r.arch_pureWeight qbar).dual, ?_, ?_⟩
  · have := (r.arch_polarizable (K := qbar) .val).dual
    rw [RSys.linePow_neg_one] at this
    exact this
  · rw [m.exhausts.dual_F, Cell.Frames.hsys, sub_self, r.arch_F_top qbar le_rfl, dotPerp_top]

theorem HTracks.assemblyStep (tate : NHodgeTate) : HTracks where
  tate := tate
  mhs r := by
    rw [HOne, ← NSys.hodge, r.hodge_dual_nsys]
    exact (r.hsys_hasMHS .val).isMHS.dual
  compact h r := by
    have := h.smooth; have := h.projective; exact avType_hOne r

end OAI.NumberTheory.Transcendence.MixedTate
