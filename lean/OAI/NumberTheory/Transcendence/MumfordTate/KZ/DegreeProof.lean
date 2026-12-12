module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.DegreeStatement
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Units
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Capture
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps
public import Mathlib.Analysis.Complex.IsIntegral

/-!
# KZ degree bound and units, geometric input
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ

open Set Filter Topology

open MumfordTate Groups Degree

local instance : Closed HGeometric := ⟨(archRule qbar).closed⟩

local instance [HComparisonTheorem] : Comparison HGeometric where
  at_sys hx :=
    let h := HGeometric.hComparison hx
    ⟨h.generic, h.group_eq, h.mhs⟩

local instance [FrameMixed] [Geo.LogComparison] [CellCapture] :
    Capture HGeometric where
  integral {d} {x} hx := by
    refine CellCapture.capture (algebraMap ℚ ℂ) hx ((cost HGeometric d).restrictScalars ℚ)
      (fun X hX n r => entry_mem_cost ((archRule qbar).geometric_rat r) ?_ ?_)
    · change r.hsys.F _ _ = _
      rw [r.hsys_F, Cell.Frames.F, X.F_eq_top _ _ le_rfl, Submodule.comap_top]
    · change r.hsys.F _ _ = _
      rw [r.hsys_F, Cell.Frames.F, X.F_eq_bot_of_lt, Submodule.comap_bot,
        LinearMap.ker_eq_bot.mpr r.bijective_B.injective]
      exact fun i => by have := hX.ge i; omega

variable [ArchTateTheory] [Geo.LogComparison] [HComparisonTheorem] [CellCapture]

theorem DegreeBound.assemblyStep : DegreeBound :=
  Degree.result

theorem PiCost.assemblyStep : PiCost := by
  refine Degree.piCost (geo := HGeometric)
    (exhibits_pi (.dual geometric_hTate)
      ⟨(2 * Complex.I)⁻¹, qbar.inv_mem (mul_mem (by simp) (Complex.isIntegral_I ℚ))⟩ ?_ ?_)
  · rw [RSys.dual_P, glDual_unit, inv_inv, hTate_P_apply, tatePeriod]
    change (2 * Complex.I)⁻¹ * _ = _
    field_simp
  · intro t
    rw [RSys.dual_T, glDual_unit, ← gl1_val, map_inv,
      show gl1 (hTate.T (t, 1)) = _ from hTate_tateAction (t, 1)]
    simp

theorem UnitsResult.assemblyStep [RatGenMHS] : PiCost → PiPeriod → UnitsResult :=
  Degree.unitsResult HGeometric

end OAI.NumberTheory.Transcendence.KZ
