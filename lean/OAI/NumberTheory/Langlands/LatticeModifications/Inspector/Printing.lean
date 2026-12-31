module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Flora
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Award
import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Law
import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Plate

/-!
# Printing joint wages and reading back exact prefix gaps

Using the ZPay technology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector


open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {I : Type} {U : UFrame I}

open Filigree Emolument ZPay

variable {y : ℕ → S.QuakeShape}

namespace Theatre
variable {T : Theatre h U y} {G : Legend.Patch l} {e : T.Exposure}
  {g : Rise l Unit} {z : ℚ} {α : Type}


private lemma printed [Fintype α] {a : α → District g} (s : Score e G a z) :
    s.Hits ∧ s.Crosses := by
  have pr := printer s.vigil s.pay
  have each (n) : (∃ M, Hit e s.P M (s.prices n) (s.stack n)) ∧
      Crossed s.vigil (fun k => (s.piece k).pages n) := by
    obtain ⟨M,pos,hi,bounded⟩ := s.bounds n
    obtain ⟨issued,cross⟩ := pr.stack M (fun k => (s.piece k).prices n)
      (fun k => (s.piece k).pages n) pos fun k =>
        pr.mono (print_mask_iff.mpr ((s.piece k).ready n)) (hi k)
    exact ⟨⟨_,pos,bounded,issued⟩,cross⟩
  exact ⟨fun n => (each n).1, fun n => (each n).2⟩

end Theatre

theorem press : Press h :=
  ⟨fun s _ => Theatre.printed s⟩

private lemma cut {v : Vigil h.tape U y} (u : Hues v) : CutPrice v u := by
  intro i A n r sound c d
  obtain ⟨_,_,bk⟩ := r.support
  exact price v c d bk r.seen r.number _ sound r.wide

theorem fares [Dust.ChartKit] [Lander.PrintedKit] : Fares h where
  cut _ _ u := cut u
  epi d _ _ := epi d
  mint _ _ _ _ zero u := issuer zero u

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
