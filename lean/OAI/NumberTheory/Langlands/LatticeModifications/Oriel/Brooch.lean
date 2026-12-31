module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Find
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Seen length from claim quote

Sibling of `Locket`, now with second plate fixed bottom
(instead of first fixed top).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG Lab Filter Supply PIT Emission XP
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false


private lemma cost {B : Bench} {l : Lamp B} (b : l.Balanced)
    {X : l.C} (A C : Sb X) :
    l.ν (A.defect C) = (len _).sb A - (len _).sb (A ⊓ C) := by
  rw [l.ν_defect, b.factor, b.dark, l.len_defect, l.len_defect]
  simp

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {p : Batch (x.machine m).N} (h : Ok U m p)
  (bal : ∀ i, (x.lamp m i).Balanced)
  {w} {r : Receipts (x.machine m) p}
  (e : Reckoning (m.station U F) (x.lamp m) w r)

include bal

omit [Serre.Available] in
lemma push_bot (P : Paint x m) :
    P.push (x.lamp m).τ = ⊥ := by
  funext i X
  change ((x.lamp m i).τ.app _).push _ = ⊥
  rw [(bal i).dark]
  simp

include e

lemma brooch (P : Paint x m) :
    Tendsto (feeQuote P ⊥ r) U.f (𝓝 ((len _).sb (crumb h P r))) := by
  let A := P.claim r
  let C := (⊥ : Paint x m).claim r
  have c : (step x U).Transfers (fun i => len _) (len _) := U.ranked_transfers _
  have bot : (step x U).sub (vault U m h) C = ⊥ :=
    le_bot_iff.mp ((step_subtle _ h bal e.bot.1).trans ((step x U).sub_bot _).le)
  have r₀ := (c.sb (vault U m h) A).sub
    (c.sb (vault U m h) (fun i => A i ⊓ C i))
  rw [(step x U).sub_inf, bot, inf_bot_eq, Length.sb_bot, sub_zero] at r₀
  exact r₀.congr (fun i => (cost (bal i) _ _).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
