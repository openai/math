/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Divergence

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/-- Uniform tiny upper error for a legal family. -/
theorem uniform_tiny {g : Scale} {s : g.R} {I : NSA.Obj} [Testable I]
    (f : I → g.R) (l : Legal f) (t : ∀ v, f v ≤ₐ[s] 0) :
    ∃ ε, 0 ≤ ε ∧ ε ≺ₐ[s] 1 ∧ ∀ v, f v ≤ ε := by
  rcases isEmpty_or_nonempty I with h | h
  · exact ⟨0,le_rfl,by trop,fun v => isEmptyElim v⟩
  obtain ⟨i,m⟩ := residue_max f l h
  exact ⟨max 0 (f i),le_max_left ..,by trop [t i],fun v => (m v).trans (le_max_right ..)⟩

namespace Template.Good

variable {e : Template} {r : ℝˢ} {s : 𝕜}

theorem aprinciple (h : e.Good) (d : Damp r) (m : ρ W ≼ₐ[s] 1)
    (f : Site → 𝕜) (l : Legal f) (C : 𝕜)
    (base : ∀ v, ¬e.On v → f v ≤ₐ[s] C)
    (step : ∀ v, e.On v → f v ≤ₐ[s] (e.dist r v).E (fun i => f (e.wire v i)))
    (v : Site) :
    f v ≤ₐ[s] C := by
  classical

  obtain ⟨ε,p,t,b⟩ := uniform_tiny (s:=s)
    (fun u : Foot => f (ival u) - if e.On (ival u) then
      (e.dist r (ival u)).E (fun i => f (e.wire (ival u) i)) else C)
    (by legal)
    (by
      intro u; split
      · trop [step (ival u) ‹_›]
      trop [base (ival u) ‹_›])
  by_cases n : ¬ e.On v
  · exact base v n
  have k := h.principle_eps d (fun v => f (ival (foot v))) (by legal) p (C+ε)
    (by
      intro v off
      have := b (foot v)
      rw [ite_eq_right (mt h.foot_iff.mp off)] at this; cash)
    (by
      intro v onv
      have := b (foot v)
      simp only [h.foot_wire onv]
      rw [atFoot (h.mem onv)] at *
      rw [ite_eq_left onv] at this; cash) v
  rw [atFoot (h.mem (not_not.mp n))] at k
  rtrop

end Template.Good

namespace Weights

/-- Variance toward a reference value. -/
theorem E_jensen_sq {g : Scale} (w : Weights) (f : Pin → g.R) (b) :
    (b - w.E f)^2 ≤ w.E (fun i => (b - f i)^2) := by
  let c := w.E f
  have t : 0 ≤ w.E (fun i => (c - f i)^2) := by focus_sum; intro; cash
  atom_sum +square at t ⊢
  cash

end Weights

namespace Template.Good

theorem flat {e : Template} {r : ℝˢ} {s : 𝕜}
    (h : e.Good) (d : Damp r) (m : ρ W ≼ₐ[s] 1)
    (f : Site → 𝕜) (l : Legal f)
    (base : ∀ v, ¬e.On v → f v = 0)
    (step : ∀ v, e.On v → (e.dist r v).E (fun i => (f v - f (e.wire v i))^2) =ₐ[s] 0)
    (v : Site) :
    f v =ₐ[s] 0 := by
  have eq (v) (t : e.On v) : f v =ₐ[s] (e.dist r v).E (fun i => f (e.wire v i)) := by
    trop [(e.dist r v).E_jensen_sq (fun i => f (e.wire v i)) (f v),step v t]
  have a := h.aprinciple d m f l 0 (fun v n => by trop [base v n])
    (fun v t => by trop [eq v t]) v
  have b := h.aprinciple d m (fun v => -f v) (by legal) 0 (fun v n => by trop [base v n])
    (by intro v t; atom_sum; trop [eq v t]) v
  trop

end Template.Good
end OAI.NumberTheory.RankCircuits.Dynamo
