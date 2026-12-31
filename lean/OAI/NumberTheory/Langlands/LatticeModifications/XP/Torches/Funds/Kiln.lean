module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KeystoneLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw

/-!
# Paid production
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches

open PIT Supply Emission

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
  {T : Theme I} {x : Years K T} {p : ∀ i, Lamp (x i).bench}
  {F G : Face} {a : ℚ} {m n : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {t : Torches x p} {d : Deck U}

namespace Funds

variable (g : t.Funds U F a m b s d) [OpenWater]
include g

lemma peer : (t.duo F a m).Peer (m.station U F) (head F a) :=
  g.aboard.sail.peer _ _ rfl g.fluent.heading g.fluent.regular.toRates fun x a h =>
    (g.lit.stretch x a h x (g.fluent.regular.white h) le_rfl).2

variable [Forge.BurstLaw]

lemma key : Keystone (t.decree U F a m) (t.office F a m) := by
  have u := g.aboard.sail.basisApproval (t.office F a m) rfl _
    g.fluent.heading g.fluent.regular
  exact g.keystone ⟨u.motion, fun _ _ _ _ => u.fired _ _ _, u.apart⟩ (g.rise g.peer)

lemma writes [HarborCore] : HarborWrites (t.decree U F a m) (t.office F a m) :=
  HarborCore.write
    (g.aboard.sail.ward _ _ g.fluent.heading g.fluent.regular.toRates g.lit.stretch)
    g.basic g.key.appro

variable [Serre.Available.{0}] [HarborCore] [KeystoneLaw] [Upper.Theorem] [GridLaw]
  [Forge.WheelLaw] [Forge.DialLaw] [DayLaw] [SwitchgearAPI]

lemma heated : t.Fueled U F a m b s :=
  let k := KeystoneLaw.kept g.key
  g.backed.fuel g.peer g.key g.writes.laws (k.ready.verified _ rfl)
    ((g.renew g.peer).rich g.basic (Upper.Theorem.good k.flat))

end Funds
end OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches
