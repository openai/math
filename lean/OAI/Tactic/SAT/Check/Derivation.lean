module

public import OAI.Tactic.SAT.Check.Routing

/-! # From checked witnesses to RUP derivations -/

@[expose] public section
namespace OAI.Tactic.SAT.Check

open SIMD

namespace Engine

variable {e : Engine}

/-- Conclusion at an event: falsity of the pivot result or contradiction. -/
def Cell.out (x : e.Cell) :=
  if x.pivot then some x.result else none

theorem Cell.out_alarm (x : e.Cell) (ha : x.alarm) : x.out = none := by
  rw [Cell.out, ite_eq_right]
  exact fun h => (x.pivot_iff.mp h).2 ha

namespace Pass

variable (h : e.Pass)
include h

/-- Find a consumer cell for each premise of the rule application
at an event. -/
private theorem consumer (x : e.Cell) (he : x.event)
    {i : Nat} (hi : i < e.d.rows) (hg : e.d.starts.group i = x.src)
    (hprem : x.out ≠ some (negateAtom (e.d.atoms.read i))) :
    ∃ y : e.Cell, y.tgt = x.tgt ∧ y.stamp = x.stamp ∧
      y.result = e.d.atoms.read i ∧ ¬ y.producer := by
  -- Find the position and show it isn't a pivot.
  have find : ∃ y : e.Cell, y.pos = i ∧ y.tgt = x.tgt ∧ y.stamp = x.stamp ∧ ¬ y.pivot := by
    by_cases hp : x.pos = i
    · refine ⟨x, hp, rfl, rfl, fun hpi => hprem ?_⟩
      rw [Cell.out, ite_eq_left hpi, h.result_eq, ite_eq_left hpi, hp]
    · obtain ⟨y, hy, ht, hs, hn⟩ := h.peer x he hi hg hp
      exact ⟨y, hy, ht, hs, fun hpi => hn (y.pivot_iff.mp hpi).1⟩
  -- It can't be a seed since the clause is an available source.
  obtain ⟨y, rfl, ht, hs, hn⟩ := find
  refine ⟨y, ht, hs, by rw [h.result_eq, ite_eq_right hn], fun hy => ?_⟩
  have := (h.is_seed y hn hy).1
  change y.src = x.src at hg
  have := h.tgt_lt x
  have := (h.source x he).earlier
  omega

/-- Derive each event, by induction on timestamp. -/
private theorem derive (x : e.Cell) (he : x.event) :
    RUP e.d e.targets x.tgt (e.free.read x.tgt) x.out := by
  induction x using (measure Cell.stamp).wf.induction with
  | h x ih =>
    apply RUP.fire (h.source x he)
    · intro hg
      obtain ⟨ha, hf⟩ := h.goal x he hg
      exact ⟨x.out_alarm ha, hf⟩
    intro i hi hg hprem
    obtain ⟨y, yt, ys, yr, yc⟩ := h.consumer x he hi hg hprem
    rw [← yr]
    by_cases hb : y.result.1
    · exact RUP.bottom hb
    -- The premise is from an earlier producer.
    obtain ⟨z, zt, zr, zs, zp⟩ := h.depends y yc hb
    rw [← yt, ← zt, ← zr]
    by_cases hp : z.pivot
    · rw [ys] at zs
      have := ih z zs (z.pivot_iff.mp hp).1
      rw [Cell.out, ite_eq_left hp] at this
      exact this
    · obtain ⟨hseed, hglobal⟩ := h.is_seed z hp zp
      rw [h.result_eq, ite_eq_right hp]
      exact RUP.seed _ (h.pos_lt z) hseed hglobal

end Pass

theorem sound (e : Engine) (hc : e.c.WF) (hd : e.d.Shape)
    (ht : e.targets ≤ e.d.size) (h : e.check) {k : W} {M : Model}
    (valid : e.d.ValidFrom k M e.targets) :
    e.d.Valid k M := by
  have hp := pass hc hd ht h
  refine valid_of_rup hc hp.ordinary ?_ valid
  intro u hu
  obtain ⟨x, rfl, he, ha⟩ := hp.alarm_exists hu
  have := hp.derive x he
  rw [x.out_alarm ha] at this
  exact ⟨_, this⟩

end Engine

end OAI.Tactic.SAT.Check
