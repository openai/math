module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GaugePeer.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GaugePeerBuild
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Markhouse.Legacy
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-! # Activating the switch desk -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GaugePeer

open _root_.CategoryTheory DG Emission Supply PIT PIT.Upper FullTest Touchdown

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
variable (g : StarFinder f U F m c)
local notation "P" => port f U F m

variable {π : (I → Tokens) → Prop} {s : ℕ → ℕ}

omit [Db.Law] in
theorem subsidize {K : Ac.{0}} [Tensor K] {T : Theme I}
    (L : Bonus.Port K T) (arm : (stock L π).Arsenal s) :
    Subsidy L.bill.edict π := by
  refine ⟨fun a b => arm.mono a b,fun a b => arm.union a b,?_⟩
  intro A x y h hx
  obtain ⟨t,v,b⟩ := arm.depot A h
  let w : Entry I Idle := ⟨x, fun _ => x, y⟩
  have c : t.Cash L.bill.edict.st w := ⟨.const hx, Wallet.const v.lane.1 hx⟩
  exact ⟨t.sample w,v.trial w c,v.start w c,rfl,rfl,b w c⟩

omit [Db.Law] in
theorem sunBudget {K : Ac.{0}} [Tensor K] {T : Theme I}
    (L : Bonus.Port K T) (a : Markhouse.DryFit L π)
    {w y} (v : L.bill.edict.Sunlet w y) :
    π (addr v.packet) := by
  apply (a.packet v.ok ?_).policy
  apply Filter.Eventually.of_forall
  intro i
  dsimp only
  rw [Batch.use_word]
  exact ⟨(v.steps i).plain,⟨(), (Batch.word_term ..).symm⟩⟩

variable [Bare.Hand] [Forge.BurstLaw] [OpenWater] [RoofLaw] [PaintLaw] [TreatyLaw] [Gear.Gels]

theorem ready {p d} (age : (f.years I).Age U p s d F m) : Desk g s d where
  free := PaintLaw.freeArsenal (P) age
  last := TreatyLaw.easy (P) age (touch (P) age).2
  light := g.focus.ready.tails.toGood
  gel e := Gear.Gels.pre (Gear.Gels.peer e) (.ofMap g.focus.gauge.look)
  sunlet _ h _ v := sunBudget (P) (Markhouse.last_fit (P) age _ h) v
  induced arm := g.induced age (subsidize (P) arm)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GaugePeer
