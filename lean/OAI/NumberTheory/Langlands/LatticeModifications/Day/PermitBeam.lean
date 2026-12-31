module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.KioskPlus
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Permit
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit.KioskClosure

/-! # Actual kiosks with arbitrary beaming daylight -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped AG.Concrete Concrete

theorem Day.kiosk_beaming [DayKit] : ∀ᶠ (t : Day) in Day.daytime,
    ∀ D : Daylight t.S, D.Beaming t.c → ∀ p, t.S.Strong p →
    ∀ e (l : t.S.Scope p) (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
    KH.KioskPlus (B := t.W.bg) D (t.c.emblem l) h := by
  filter_upwards [Day.permit_beaming] with t permit D hd p hp e l h
  exact (permit D hd p hp e l h).activate

end OAI.NumberTheory.Langlands.LatticeModifications
