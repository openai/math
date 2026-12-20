module

public import OAI.NumberTheory.ShaFiniteness.Activation.Scene
public import OAI.NumberTheory.ShaFiniteness.Cross.Dose
public import OAI.NumberTheory.ShaFiniteness.Chi.Score

/-!
# Marker dosing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Activation.Scene
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

lemma cheap_marker (v) : Lives c.S.cheapLattice (c.marker v) := by
  unfold marker Meter.f
  apply Lives.dil
  exact c.S.cheap_read _

def dose : c.S.Dose d.arena.p where
  active := d.arena.unram
  g := Chi.grid u c.q
  Q v := Chi.charge u c.q (c.marker v)
  supports _ := Chi.supports_charge ..
  hi := Chi.hi ..
  cheap v := (((c.cheap_marker v).dil _).shift _).round _

lemma cut_dose (v) (i : Fin c.dose.g.n) :
    cut (c.dose.Q v) (c.dose.g i.succ) = cut (c.marker v) (Chi.pull u c.q (c.dose.g i.succ)) :=
  Chi.cut_charge ..

lemma cash_eq : c.cash = Chi.cash u c.q := by unfold cash Chi.cash Chi.mult; ring

lemma near (v) :
    dist (shift (c.dose.Q v) c.cash) (c.target v) ≤ scale c.q / u.P := by
  rw [c.cash_eq]
  exact Chi.near _ _ c.S.meter (c.balanced v) c.entropy_lo c.entropy_hi c.S.rate_state

lemma act_marker {g : Gate} (h : ∀ x, c.l.mark (g x) = c.l.mark x) (v) :
    c.S.meter.act g (c.marker v) = c.marker v :=
  c.S.meter.act_f _ g (c.balanced v) (c.balanced v) (by simp [h])

lemma fixed {g : Gate} (h : ∀ x, c.l.mark (g x) = c.l.mark x) : c.dose.Fixed g := by
  intro v
  rw [← c.S.action]
  change push (c.S.meter.action g) (Chi.charge _ _ (c.marker v)) =
    Chi.charge u c.q (c.marker v)
  have p := (c.S.meter.action g).toPush
  rw [Chi.charge, p.push_round, p.push_shift, p.push_dil, show push _ _ =
    c.S.meter.act g (c.marker v) from rfl, c.act_marker h]

end Activation.Scene
end OAI.NumberTheory.ShaFiniteness
