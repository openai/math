module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI

/-!
# Scalar period of paid deposits

The scalar mark arrow vanishes as soon as its depth reaches
the window width. Companion to `Wall.Counter.Handshake.over`.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open _root_.CategoryTheory PIT Supply Emission Wall DG
open scoped NNRat

variable [Serre.Available.{0}]
    [AngleLaw] [BillingLaw] [ReliefAPI] [Test.PushLaw]

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R} {x : Years K T} {U : UFrame I}
    {F : Face} {m : T.Records} {p : x.Wide} {P : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) P} {b : x.Buttons} {j : ℕ → ℕ}

omit [Serre.Available] [AngleLaw] [BillingLaw] in
lemma stop
    {M : Machine I} {D : Type} [AddCommGroup D]
    {e : Edict M D P.ι} {b : P.E →+ D}
    (h : P.Bond e b) {d} (g : P.Radiant e b d true)
    {C : DGCat.{0}} [Stable C]
    (q : Price C.triCat) (a : e.program.test.Feasible C) :
    ∀ X, ((Counter.Covenant.cash P _ (P.relief e b) q a).mark d).arrow X = 0 := by
  obtain ⟨c,s,t⟩ := g
  obtain ⟨η,v,w⟩ := ReliefAPI.sunny c h.basic (h.accord.eff d) s t
  exact fun X => (Test.PushLaw.undo _ η v _ X).2 (w rfl)

omit [Serre.Available] [AngleLaw] [BillingLaw] [ReliefAPI] [Test.PushLaw] in
lemma Fits.emit_over (h : D.Fits b j) (r : ℚ≥0)
    (hr : D.q.W ≤ (r : ℝ) * D.price.depth) :
    ∃ a, D.teller.emits (r • P.costs.scalar).val a true := by
  have pos : 0 < r := by
    have : 0 < (r : ℝ) := pos_of_mul_pos_left (h.ready.window.trans_le hr) h.tiler.pos.le
    exact_mod_cast this
  by_cases z : P.costs.scalar.val = 0
  · simpa [z] using h.toPosted.kill true
  exact ⟨_,r,pos,(z · |>.elim),rfl,rfl,fun _ => hr⟩

theorem Fits.over (h : D.Fits b j) (r : ℚ≥0)
    (hr : D.q.W ≤ (r : ℝ) * D.price.depth) :
    ∀ X, (D.passbook.till.mark (r • P.costs.scalar)).arrow X = 0 := by
  have em := h.emit_over r hr
  have k := h.window.honest
  rw [h.sends.passbook]
  exact stop k.bond (k.radiant em) D.berth.mint.metal.price h.sends.feasible

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
