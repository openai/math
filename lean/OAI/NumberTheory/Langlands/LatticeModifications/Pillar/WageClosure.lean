module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Ledger
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual.Slab
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual.Twists
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual.WageMic
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.SalaryKit
import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Twins

/-! Pillar closures. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

public theorem pillarKit : Kit := by
  have := Mirror.boardKit
  exact kit

public theorem wageKit : WageKit := by
  have : Kit.{1} := pillarKit
  constructor
  intro _ _ _ _ _ _ _ _ q v
  exact {
    report := v.reports
    carriage k _ _ _ e _ _ _ _ := v.carriage k e
    small := Annual.small_of_raw v.toValid
    ble := Annual.ble_of_incl v.toValid
    cubic _ := v.cubic
    flat _ := v.flat
    slab _ l c := Annual.Rink.slab ⟨v,c,l⟩
    roofed := v.roofed
    mic f t h _ _ _ _ := v.mic f t h
    twines l := Annual.Braided.twines v l.lax }

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
