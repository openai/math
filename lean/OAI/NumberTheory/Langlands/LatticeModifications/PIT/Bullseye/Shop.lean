module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye.Strike
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Glide
public import OAI.NumberTheory.Langlands.LatticeModifications.Compass

/-!
# Common wheel sighting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye

open scoped Ac
open Probe _root_.Filter

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {x : Bullseye M D ι}
    {m n : x.Copy} [Serre.Available.{0}]
    {L : Lab ι} {b c : ℕ} {r u v : ℝ}
    {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Abacus M D (Line ℚ d)} {s : Lab.Stencil σ ι}

open Forge Supply Teller

lemma sight [DialLaw] {p : σ → Forge M} {θ : σ → ℚ →+ Entry I D}
    (left : Print m L b) (right : Print n L c)
    (s : Spans (compass x.head θ) L x.head.cone)
    (a : Factory p m.bill.edict θ) (b : Factory p n.bill.edict θ) :
    Sight m n L := by
  obtain ⟨_,plan,_⟩ := fresh_plan left.basic.toBasic Usage.empty
  obtain ⟨t,ht⟩ := Countable.exists_injective_nat σ
  choose k _ g using fun i =>
    ((deploy_slow plan (a.stocks i) (a.backs i) (t i)).and
      (deploy_slow (e := n.bill.edict) plan (b.stocks i) (b.backs i) (t i))).exists
  have u := ok_make plan ht (fun i => (g i).1)
  have v := ok_make (e := n.bill.edict) plan ht (fun i => (g i).2)
  have w := Wheel.valid (B := m.bill) u left.toSetup left.basic
  exact ⟨_,inferInstance,_,_,_,_,s.covers,s.enters,w,
    ⟨⟨w.pos,w.scaled,w.packet,w.seed⟩,DialLaw.calibrated v right.basic⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye
