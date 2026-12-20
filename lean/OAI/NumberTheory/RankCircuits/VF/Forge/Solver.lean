/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Seek
public import OAI.NumberTheory.RankCircuits.VF.Forge.Quench
public import OAI.NumberTheory.RankCircuits.VF.Forge.Up
public import OAI.NumberTheory.RankCircuits.VF.Forge.Sheen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable {z : Archive} {s : Slot}
variable [PlaceAPI]

variable {p : Pair} {X : Wind z} {Y : Flurries z p}
variable {Z : Core z} {R : Wind z} {T : Flurries z p}

variable [SQ.Soundness] [SQ.Tight]

theorem Fired.chilled (h : Fired X Z) (hs : s.Good pin) (u) :
    Chilled (((extract Z).Y s).cut u) where
  good := hs
  hueFixed c t := by
    have m := t.stalk
    rw [hue_stem] at m
    rw [lance,hue_stem]
    exact (((h.kindled.portrait hs).cut u).paid.invariant (fine z hs)
      (by xtrop only [m])).weaken_eye (by xtrop only [])
  spun a := a.fixed h hs u

theorem Fired.dawn (h : Fired X Z) : Dawn (extract Z) := by
  have k := h.kindled
  exact {
    onY := k.onY
    onK := k.onK
    stable31 := k.stable31
    spectator := fun hs P m u => (h.chilled hs u).fixed m
    res := k.res
    length := fun hs ht u => (k.lengthY hs u).trans (k.lengthY ht u).symm
    budget := fun hs u => (k.budget_pair hs u).1
    junction := ⟨_,k.junction⟩
    vx := k.vx
    ev := k.ev
    lengthK := k.lengthK
    budgetK := k.budgetK
  }

variable [SQ.VFSweep]

theorem Fired.produced (h : Fired X Z) : Produced X (extract Z) where
  toDawn := h.dawn
  forecast l := h.forecast l (h.kindled.portrait (by xtrop only [l]))
  height := h.kindled.height

/-- VF production, from the square inputs. -/
theorem solver : Producer := by
  apply producer_of_sleet
  intro z I _ X l
  obtain ⟨Z,zLegal,h⟩ := fire X l
  exact ⟨fun i => extract (Z i),by legal,fun i hi => (h i hi).produced⟩

end OAI.NumberTheory.RankCircuits.VF.Forge
