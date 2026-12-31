module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LoggiaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Packed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateClosure

/-! # Permit for an actual kiosk -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped AG.Concrete Concrete

theorem Day.permit_beaming [DayKit] : ∀ᶠ (t : Day) in Day.daytime,
    ∀ D : Daylight t.S, D.Beaming t.c → ∀ p, t.S.Strong p →
    ∀ e (l : t.S.Scope p) (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
    KH.Permit (B := t.W.bg) D t.c h := by
  filter_upwards [Day.census_basic, Day.perennial, Day.solarium_beaming, Day.ecology]
    with t basic per hsol eco D hd p hp e l h
  have sol := hsol D hd
  have packed := eco.gains (W := t.W) t.hd per p hp e l
  have good := t.W.good_o p e hp l
  exact {
    basic := basic
    estate := Wall.Bunker.estateAPI _
    dim := t.hd
    warm := packed.house.toWarm
    wages := ⟨_, packed.licenses⟩
    beaming := sol.beaming
    bright := sol.bright good
    prismatic := sol.prismatic good
    settles := sol.treaty.settles good
  }

theorem Day.permit [DayKit] : ∀ᶠ (t : Day) in Day.daytime, ∀ p, t.S.Strong p →
    ∀ e (l : t.S.Scope p) (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
    KH.Permit (B := t.W.bg) t.d t.c h := by
  filter_upwards [Day.solarium, Day.permit_beaming] with t sol f
  exact f _ sol.beaming

end OAI.NumberTheory.Langlands.LatticeModifications
