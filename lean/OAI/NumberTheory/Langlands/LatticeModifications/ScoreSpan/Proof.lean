module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Roster
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Day
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Equip

/-!
# Assembly of shadows in every excellent palace
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
open scoped Ac

open ArithmeticIntersections Arith Stack _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
variable (W : Palace S) [W.Excellent]

private lemma stock (p : Nat.Primes) (e : (W.B.prime p).Eval) :
    Nonempty (Equipment (W.act p e).cast) := by
  have rank : Low.rank (W.act p e).cast = (len W.B.R.N : W.B.R.N → ℝ) := by
    rw [← Palace.Excellent.mass p e]
    funext X
    exact (len_gen ((W.act p e).cast X)).symm.trans ((len _).sb_top _).symm
  exact equipped rank (Palace.Excellent.strong (W := W))

theorem proof [BT.AptAPI.{0}] [FeedbackKit] (ok : S.OkLie)
    (traj : ∀ p : Nat.Primes, S.Strong p → ∀ l : S.Scope p, l.Kinematics ∧ l.HeightLaws) :
    Shadows W.toAtrium := by
  intro p hs l I U _ y r A hr n ε he
  have fb : (W.fleet p).Feedback := FeedbackKit.feedback _ (W.rigorous p)
  have cl := fb.clarity (traj p hs l).1 (traj p hs l).2
  filter_upwards [good_day ok fb cl hr n he] with i h e
  obtain ⟨q, hq, pow, ready⟩ := h
  obtain ⟨E⟩ := stock W p e
  refine shade_point (W.member p e).toValid E ?_ (W.stored p e).attained
    hq (ready (roster W.toAtrium p e)) he.le pow
  intro T
  exact ⟨W.f.rep.wire T, ⟨IsoA.refl _⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
