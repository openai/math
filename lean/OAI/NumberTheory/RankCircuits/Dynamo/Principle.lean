/- Changed for OAI.NumberTheory.EllipticRank: restrict absorb to Foot. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Foot
public import OAI.NumberTheory.RankCircuits.Dynamo.Fixed
public import OAI.NumberTheory.RankCircuits.Dynamo.Damping
public import OAI.NumberTheory.RankCircuits.Hearth.Mean

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Template

/-- Costs-to-go bounds in top field. -/
def life (e : Template) (v : Site) : 𝕜 :=
  topS.res' (max 0 (min (e.barrier v) netCap)) (by trop)

@[legal] theorem legal_life : Legal life := by unfold life; legal

theorem life_bounds (e : Template) (v : Site) :
    0 ≤ e.life v ∧ e.life v ≤ ρ netCap := by unfold life Scale.res'; rtrop

namespace Good
variable {e : Template} (h : e.Good) {r : ℝˢ}
include h

theorem life (v : Site) : e.life v = ρ (e.barrier v) := by
  obtain ⟨a,b⟩ := h.barrier_bounds v
  rw [Template.life,Scale.res',min_eq_left b,max_eq_right a]

theorem life_step (d : Damp r) {v} (t : e.On v) :
    (e.dist r v).E (fun p => e.life (e.wire v p)) + 1 ≤ e.life v := by
  have b := h.barrier_bounds v
  have k := h.barrier_step t d
  have m : 0 ≤ (e.dist r v).avg (fun p => e.barrier (e.wire v p)) := by
    focus_sum; exact fun _ => (h.barrier_bounds _).1
  simp only [h.life]
  rw [← Weights.res_avg]
  · rtrop
  exact fun p => by trop [h.barrier_bounds (e.wire v p)]

theorem principle_eps (d : Damp r)
    (f : Site → 𝕜) (l : Legal f) {ε} (p : 0 ≤ ε) (C : 𝕜)
    (base : ∀ v, ¬e.On v → f v ≤ C)
    (step : ∀ v, e.On v → f v ≤ (e.dist r v).E (fun i => f (e.wire v i)) + ε)
    (v : Site) :
    f v ≤ C + ρ netCap * ε := by
  have k : f v - C ≤ e.life v * ε := by
    by_cases t : e.On v
    · rw [← atFoot (h.mem t)]
      apply absorb (fun u : Foot => f (ival u) - C) (fun u => e.life (ival u))
        (by legal) (by legal) ε _ p
      intro u
      have b := (e.life_bounds (ival u)).1
      refine ⟨b, ?_⟩
      by_cases t : e.On (ival u)
      · right
        refine ⟨e.dist r (ival u),fun i => foot (e.wire (ival u) i),?_⟩
        simp only [h.foot_wire t]
        refine ⟨h.life_step d t,?_⟩
        atom_sum
        cash [step _ t]
      left; cash [base _ t]
    cash [base _ t,(e.life_bounds v).1]
  cash [(e.life_bounds v).2]

theorem principle (d : Damp r)
    (f : Site → 𝕜) (l : Legal f) (C : 𝕜)
    (base : ∀ v, ¬e.On v → f v ≤ C)
    (step : ∀ v, e.On v → f v ≤ (e.dist r v).E (fun i => f (e.wire v i)))
    (v : Site) :
    f v ≤ C := by
  simpa using h.principle_eps d f l (ε := 0) le_rfl C base
    (by simpa using step) v

end Good
end Template
end OAI.NumberTheory.RankCircuits.Dynamo
