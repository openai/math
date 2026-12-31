module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Find
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Xray
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-! # Witness slot at the seed evaluator -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {U : UFrame I} {F : Face} {m : T.Records}
  {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {w : (x.scene U F m).seed.Obj}
  {b : x.Buttons} {s : ℕ → ℕ}
  {X : (x.venue U c F m).C.Obj} {f : X ⟶ ((x.scene U F m).gen c).obj w}
  {P Q R : Paint x m}

structure WitnessSlot
    (w : (x.scene U F m).seed.Obj) (p : (bare x U F m).test.Packet) : Prop where
  live : (bare x U F m).roll.live w p
  ok : Ok U m (port U F m w p).box
  forms : Receipts.Valid U (Office.forms (x.machine m) (port U F m w p).box)
  rates : RatesHere F (port U F m w p).tag.width
    (fun P => crumb ok P (Office.forms _ _))

namespace WitnessSlot

variable {p : (bare x U F m).test.Packet} (a : WitnessSlot w p)

abbrev coin (P : Paint x m) := crumb a.ok P (Office.forms _ _)

end WitnessSlot

variable {p : (bare x U F m).test.Packet}

theorem witnessSlot [CastLaw] [Service] [MonocleAPI] [OpenWater] [HarborCore]
    {t : Narrow x} {a : ℚ} (hb : t.Backed U F a m b s)
    (live : (bare x U F m).roll.live w p) :
    WitnessSlot w p := by
  have k := hb.choose_spec
  have z := (xray_bino hb.life.polished.toStocked
    (show BareLive p a w 0 from live_zero k.lit.pos live)).paid
  obtain ⟨v⟩ := MonocleAPI.get hb
  have h := k.aboard.sail.anchor
  have forms := z.swarm.forms h.wealth
  exact ⟨live, v.ok z, forms,
    crumb_rates _ k.age.lamp (HarborCore.reckon h z.swarm forms)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
