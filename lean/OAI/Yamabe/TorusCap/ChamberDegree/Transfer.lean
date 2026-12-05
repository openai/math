module

public import OAI.Yamabe.TorusCap.ChamberDegree.ExteriorBasic
public import OAI.Yamabe.TorusCap.Chambers.Labels
import OAI.Yamabe.TorusCap.Chambers.Chamber
import OAI.Yamabe.TorusCap.Chambers.LabelFacts
import OAI.Yamabe.TorusCap.ChamberDegree.WallBridge
import OAI.Yamabe.TorusCap.ChamberDegree.Constancy
import OAI.Yamabe.TorusCap.Chambers.Transfer

namespace OAI

/-!
# Exterior transfer theorem

* `ExteriorData.active`: transport weak degree between active labels.
* `ExteriorData.inactive`: inactivity propagation between inactive labels.
-/

public section

namespace Yamabe.TorusCap.ChamberDegree.ExteriorData

open Yamabe.TorusCap.Chambers Yamabe.Monopole

private theorem mul_vanish (n : ℕ) (hn : n ≠ 0) (d : Option ℕ) :
    (d.map (n * ·) ≠ none → d.map (n * ·) = some 0) ↔
      (d ≠ none → d = some 0) := by
  cases d <;>
    simp only [Option.map, Option.some.injEq, mul_eq_zero, hn, false_or, ne_eq, reduceCtorEq]

variable (D : ExteriorData) (hD : D.DegreeHypotheses)
include hD

/-- The absolute degree (option-valued) survives calibration-label transfer. -/
theorem active : D.weakDegree active₃ = D.weakDegree active₂ := by
  obtain ⟨c, h₂, h₃⟩ := active_transfer
  have h := hD.flagDegree_const c h₃ h₂
  rw [D.nonres_transfer hD _ _ h₂ (res_labels₂ active₂_mem),
      D.nonres_transfer hD _ _ h₃ (res_labels₃ active₃_mem),
      roots_active₂, roots_active₃] at h
  simpa only [Finset.card_empty, pow_zero, one_mul, Option.map_id'] using h

/-- If all inactive p=2 labels are non-contributing (zero degree or undefined),
so are all inactive p=3 labels. -/
theorem inactive
    (h : ∀ t ∈ inactive₂, D.weakDegree t ≠ none → D.weakDegree t = some 0) :
    ∀ t ∈ labels₃, t ≠ active₃ → D.weakDegree t ≠ none → D.weakDegree t = some 0 := by
  -- pick chamber degrees
  let d := fun c : Chamber => D.flagDegree c c.nonempty_cell.some
  have atCell (c : Chamber) {t} (ht : t ∈ c.cell) : d c = D.flagDegree c t :=
    hD.flagDegree_const c c.nonempty_cell.some_mem ht
  -- chamber and weak tests agree on contribution at a matter-nonresonant label,
  -- even if the natural gauge group here is larger than that of the chamber
  have noncontributing (t : TorusAngles) (c : Chamber) (ht : t ∈ c.cell) (nr : t.res = ∅) :
      (d c ≠ none → d c = some 0) ↔ (D.weakDegree t ≠ none → D.weakDegree t = some 0) := by
    rw [atCell c ht, D.nonres_transfer hD t c ht nr]
    exact mul_vanish _ (pow_ne_zero _ (by decide)) _
  have wall (w : Wall) : WallLaw (fun i => d (w.sector i)) := by
    rw [show (fun i => d (w.sector i)) = _ from funext fun i => atCell _ (w.incident i)]
    exact D.wall_law hD w
  have initial := fun t (ht : t ∈ inactive₂) c hc =>
    (noncontributing t c hc (res_labels₂ (Set.mem_insert_of_mem _ ht))).2 (h t ht)
  intro t ht hne
  obtain ⟨c, hm, hc⟩ := Chambers.transport d wall initial t ht hne
  exact (noncontributing t c hm (res_labels₃ ht)).1 hc

end Yamabe.TorusCap.ChamberDegree.ExteriorData

end

end OAI
