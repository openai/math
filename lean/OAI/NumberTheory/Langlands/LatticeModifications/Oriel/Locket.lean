module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Find
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Claim defect in a vault -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open scoped Topology

private lemma annual_cost {B : Bench} {l : Lamp B} (b : l.Balanced)
    {X : l.C} (A C : Sb X) :
    l.ν (A.defect C) = (len _).sb A - (len _).sb (A ⊓ C) := by
  rw [l.ν_defect, b.factor, b.dark, l.len_defect, l.len_defect]
  simp

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {t : Narrow x}
  {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {p : Batch (x.machine m).N} (h : Ok U m p)
  (bal : ∀ i, (x.lamp m i).Balanced)
  {w} {r : Receipts (x.machine m) p}
  (e : Reckoning (m.station U F) (x.lamp m) w r)

include bal e

lemma locket (P : Paint x m) :
    Tendsto (feeQuote ⊤ P r) U.f
      (𝓝 (len _ (vault U m h) - len _ (crumb h P r).obj)) := by
  let A := (⊤ : Paint x m).claim r
  let C := P.claim r
  have c : (step x U).Transfers (fun i => len _) (len _) := U.ranked_transfers _
  have top : (step x U).sub (vault U m h) A = ⊤ := (crumb_rates h bal e).top
  have r₀ := (c.sb (vault U m h) A).sub
    (c.sb (vault U m h) (fun i => A i ⊓ C i))
  rw [(step x U).sub_inf, top, top_inf_eq, Length.sb_top] at r₀
  exact r₀.congr (fun i => (annual_cost (bal i) _ _).symm)


end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
