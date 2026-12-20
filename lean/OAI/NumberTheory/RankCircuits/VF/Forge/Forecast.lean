/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Frost
public import OAI.NumberTheory.RankCircuits.Flags.Extract

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


theorem dial_extract {κ : HX.Sig Camp.main.G} {C : HX Camp.main.G κ} {V : C.Obj} {X : V.Flag}
    (grid : X.On dial) (h : V.Sub → Camp.main.G.R)
    (lo : ∀ t, -1 ≤ h (X.cut t)) (top : h ⊤ ≤ 1) (bot : h ⊥ ≤ 1)
    (b : X.lift h ≤ Camp.main.G.res (Q 3100)) (t)
    (l : Legal h := by legal) :
    h (X.cut t) ≤ Camp.main.G.res (Q 3600) := by
  have one : 1 ≤ Camp.main.G.res (Q 3600) := by rtrop
  rcases dial.cases t with ht|ht|⟨i,hi⟩
  · rw [grid.low ht]; exact top.trans one
  · rw [grid.high ht]; exact bot.trans one
  have m := grid.mass_le_lift (dial_mesh.massFloor) h (-1) (fun t _ => lo t) hi.inside
  rw [dial_mesh.lo,dial_mesh.hi] at m
  rtrop only [top, bot, b, m]

variable {z : Archive} {s : Slot}
variable [PlaceAPI]

variable [SQ.Passage] {X : Wind z} {Y : Snow z s}

theorem dial_expense {a : Flank} (r : Region z a) {X} (grid : X.On dial)
    (b : r.charge X ≤ Camp.main.G.res (Q 3100)) (t) :
    r.expense (X.cut t) ≤ Camp.main.G.res (Q 3600) := by
  rw [r.charge_eq] at b
  exact dial_extract grid r.expense
    (fun t => by trop -triggers only [r.expense_nonneg (X.cut t)])
    (by trop -triggers only [r.expense_top])
    (by rw [r.expense_bot]; simp) b t

theorem Frost.forecast (y : Frost s X Y) (x : Sleet X)
    {o : Output z} (h : Y.Hazy mist (o.Y s)) :
    ∃ F, Forecast X o s F := by
  obtain ⟨p,cheap⟩ := cool_low dial y.low (box_dial y.box)
  refine ⟨Y.round p, {
    onDial := Y.round_on p
    budget := fun t => ?_
    near := ((dial_hazy y.box p).symm.trans h).eq (mist_G z)
    optimal := fun T t => AlmostLE.trans (outlook_cool x.box y.box ?_ cheap) (y.optimal x t)
  }⟩
  · have a : z.main.G.res (Q 3000) ≤ z.main.G.res (Q 3100) := by rtrop
    exact (dial_expense (z.lReg y.low) (Y.round_on p) ((cheap.trans (y.height x)).trans a) t).trans (by rtrop)
  · rw [CutMap.map_round]
    exact dial_hazy (y.box.map (rise z s)) p

end OAI.NumberTheory.RankCircuits.VF.Forge
