module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.SocketPower
public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.Exhibit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.LumenAux.Luminosity

/-! Gate ingredients in armor windows. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Armor

open CategoryTheory.Langlands

open PIT
open scoped Ac

variable [ActionRealization.{0}] (A : Armor) (v : A.View)

theorem gate_open [RotorKit.{0,0}] : (A.socket v).palet.RotorGate := by
  obtain ⟨w,-,cw⟩ := (A.socket v).exists_power (A.backlit v)
  let r : (A.socket v).palet.Realization :=
    ⟨w.T,w.scales,w.m,fun Y _ x => (cw Y x).symm⟩
  intro X Y Z x hx
  exact r.gate hx

theorem charges : (A.socket v).palet.ColumnMono := by
  obtain ⟨w,-,cw⟩ := (A.socket v).exists_power (A.backlit v)
  have h : (A.lamp v).eye.Rich := A.rich v
  have l := Lamp.lit_power h w
  intro X P Q Y p q e S
  have eq Z : l.palet.wr S Z = (A.socket v).palet.wr S Z :=
    (Lamp.wr_cylinder h w S Z).trans (cw Z S)
  rw [← eq,← eq]
  exact Lamp.LumenAux.passive_mono h w l e S

end OAI.NumberTheory.Langlands.LatticeModifications.Armor
