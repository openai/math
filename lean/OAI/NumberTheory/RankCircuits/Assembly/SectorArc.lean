module

public import OAI.NumberTheory.RankCircuits.Assembly.Sector
public import OAI.NumberTheory.RankCircuits.Assembly.Route

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth Square

set_option synthInstance.maxSize 4096


theorem Strip.sector_I (q : Strip) (D : Dial) (ε : ℝˢ) (a : D.Arc) :
    ((q.slot ε).sector a).I = q.arc D a := by
  rw [Slot.sector_I,Slot.rim,Slot.threadWidth,q.slot_ell,q.slot_a,
    show hlog (std q.s) = std q.x by standardize; exact Real.log_exp _,
    add_comm]
  rfl

theorem Strip.sector_eq (q : Strip) (D : Dial) (ε : ℝˢ) (a : D.Arc)
    (s : Slot) (h : s.I = q.arc D a) (w : s.t = (q.slot ε).t) :
    s = (q.slot ε).sector a :=
  Slot.ext (h.trans (q.sector_I D ε a).symm) (w.trans (Slot.sector_t ..).symm)
