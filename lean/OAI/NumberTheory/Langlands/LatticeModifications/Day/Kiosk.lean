module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.KioskPlus
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit.KioskClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Permit

/-! # Actual kiosks -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped AG.Concrete Concrete

theorem Day.kiosk [DayKit] : ∀ᶠ (t : Day) in Day.daytime, ∀ p, t.S.Strong p →
    ∀ e (l : t.S.Scope p) (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
    KH.KioskPlus (B := t.W.bg) t.d (t.c.emblem l) h := by
  filter_upwards [Day.permit] with t permit p hp e l h
  exact (permit p hp e l h).activate

end OAI.NumberTheory.Langlands.LatticeModifications
