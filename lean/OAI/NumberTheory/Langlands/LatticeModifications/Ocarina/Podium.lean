module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Viewport

/-! # Desk licenses for positive readings -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
open PIT

variable {I D ι : Type} {M : Machine I}

theorem license [OpenWater] [HarborCore] [AddCommGroup D] {o : Office M D}
    {e : Edict M D ι} (k : Keystone e o) : o.Laws e :=
  let w := k.aboard.sail.ward o.duo e.head k.basic.heading k.regular.toRates k.regular.stretch
  (HarborCore.write w k.basic k.appro).laws

variable {s : Station I} {v : Viewer M}

theorem glass (d : Bare.Dock s v.lamp) : v.ClearGlass :=
  ⟨d.depth, d.factor⟩

theorem everything [Serre.Available.{0}] [Bare.Hand] (d : Bare.Dock s v.lamp) {p}
    (h : Valuable s (bareHead s.F) p) : (bareOffice s.F v).FullWindow s p := by
  obtain ⟨hi, lo⟩ := (Bare.Hand.ready (v := v) d).room p h
  have a := (subtle_iff_air ..).mp hi.2
  have b := (subtle_iff_air ..).mp lo.1
  rw [Fuse.cut_top] at a
  rw [Fuse.cut_bot] at b
  exact ⟨top_unique a, bot_unique b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
