module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Unison
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.BiasClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ScriptClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WispyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MultiplexDay
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.BoothAPI.BoothClosure

/-! # Consensus at Day -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab WT AG AG.Space Emission _root_.Filter
open scoped AG.Concrete LatticeModifications.Concrete
set_option autoImplicit false

theorem consensus [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, Payroll t.W ∧
      BookLaw ∧ SealLaw ∧ TillLaw ∧ Collapse.RateTheorem ∧
      Theme.GrowLaw ∧ DayLaw ∧ BareLaw ∧ BoothAPI ∧
      ∀ [Payroll t.W] (x : Concourse t.W),
        let R := x.P.l.roster Unit
        ∃ _ : MarkProper R.p R.k R.n R.E,
        ∃ _ : ReelBase R,
          R.Valid ∧ ChowPointAPI R.k ∧ ProperCancel (Space R.k) ∧ Launch R ∧
          ∀ {g : Rise x.P.l Unit} {z : g.Tags} {j} {d : Diadem g} {k : Crown d},
            x.P.Brief z x.ambient j k t.c → x.Lit z x.ambient → x.Consensus z j k t.c := by
  let := themeGrow
  let := DayLaw.proved
  let := bareDepotLaw
  let := BoothAPI.proved
  filter_upwards [scripted, weather, payor, bias, Day.producer] with t s w pay slim pro
  let := w.1
  obtain ⟨payroll,b,se,ti,r,h⟩ := s
  refine ⟨payroll, b,se,ti,r, themeGrow, DayLaw.proved, bareDepotLaw, BoothAPI.proved, ?_⟩
  intro _ x
  obtain ⟨m,_,reel,v,c,o,basis,_⟩ := h x.P
  exact ⟨m,reel,v,c,o,basis,fun E ok =>
    (x.program (pro _ x.P.strong x.P.e x.P.l (Payroll.warranty x.P.toDonor))
      pay slim E ok).consensus basis⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
