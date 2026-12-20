/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Reload

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable {z : Archive} {s : Slot}
variable [PlaceAPI]

variable {p : Pair} {X : Wind z} {Y : Flurries z p}
variable {Z : Core z} {R : Wind z} {T : Flurries z p}

@[trop_unfold] abbrev spark := Q 4100

/-- The outcome we keep for extracting dawn. On the dial, clean,
with high portrait, and fuel bounded through mist. -/
structure Kindled (X : Wind z) (Z : Core z) : Prop where
  sleet : Sleet X
  grid : Z.On dial
  clean : z.vf.CleanFlag spark Z
  high : ∃ R : Wind z, R.On dial ∧ z.vf.Portrait hiSlot Z R ∧
    fuel Z R ≤ₐ[z.main.G.res mist.v] highCost z X

theorem Run.kindled (r : Run p X Y Z R T)
    {u : dial.Pick} (k : u.Minimizes (strike Z R)) :
    Kindled X (Z.round u) where
  sleet := r.sleet
  grid := Z.round_on u
  clean := by
    have c := round_clean r.response.clean r.response.box u
    exact ⟨c.fits,fun t => (c.cut t).up (trio_C z p) (by xtrop)⟩
  high := ⟨_,R.round_on u,
    round_portrait r.response.portraitH r.response.box r.response.boxH u,r.round_fuel k⟩

namespace Kindled
variable (h : Kindled X Z)
include h

theorem box : Z.box amplitude := dial_box h.grid

variable [SQ.Passage] [SQ.Tight]

theorem scaled (t) : z.main.G.res lever * z.vf.debt (Z.cut t) ≤ z.main.G.res (Q 3600) := by
  obtain ⟨R,d,-,k⟩ := h.high
  apply dial_extract h.grid (fun U => z.main.G.res lever * z.vf.debt U) _ _ _ _ t
  · intro u
    xrtrop only [SQ.Setup.debt_nonneg (h.clean.fixed.cut u)]
  · rw [z.vf.debt_top]; simp
  · rw [z.vf.debt_bot]; simp
  · rw [Flag.lift_mul ..]
    change _ * z.vf.deficit Z ≤ _
    unfold fuel at k
    xrtrop only [k,h.sleet.height,high_floor (dial_box d)]

/-- Debt under firm control even after taking individual cuts. -/
theorem debt (t) : |(z.vf.debt (Z.cut t)).val| ≤ wickRatio * Q 3700 := by
  xrtrop only [h.scaled t,SQ.Setup.debt_nonneg (h.clean.fixed.cut t)]

end Kindled

end OAI.NumberTheory.RankCircuits.VF.Forge
