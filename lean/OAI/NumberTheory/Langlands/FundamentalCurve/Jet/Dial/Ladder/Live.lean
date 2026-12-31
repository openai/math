module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Ladder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.VisiblePP

/-!
# Live families
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Ladder

variable {R : Arith} {L : ℝ} {P : PrimePlaces R} {s : Set Nat.Primes} {B : Box L}
  {D : Ladder P s B}

structure Live (D : Ladder P s B) (U : ∀ w, (D.F w).Cut) : Prop where
  fixed : D.Fixed U
  vis (w) : (D.F w).Visible (U w)

namespace Sound

variable (h : D.Sound) {U V : ∀ w, (D.F w).Cut}
include h

lemma live (e : D.Fixed U) {u} (x : (D.F u).Visible (U u)) :
    D.Live U := by
  refine ⟨e, fun w => ?_⟩
  obtain ⟨p,hp⟩ := h.infinite.nonempty
  rcases le_total u w with le | le
  · rw [← e hp le]
    exact x.push _ _
  · have y := x.pull _ (D.step p w u)
    rwa [← e hp le, (h.iso hp le).monic.pull_push] at y

lemma top : D.Live (fun _ => ⊤) :=
  ⟨fun _ _ _ hp le => (Mor.push_top _).trans (h.iso hp le).epic.range, fun _ => .top _⟩

lemma inf (x : D.Live U) (y : D.Live V) : D.Live (fun w => U w ⊓ V w) where
  fixed _ _ _ hp le := by
    dsimp only
    rw [(h.iso hp le).monic.push_inf, x.fixed hp le, y.fixed hp le]
  vis w := (x.vis w).inf (y.vis w)

end Sound

lemma Live.bot (D : Ladder P s B) : D.Live (fun _ => ⊥) :=
  ⟨fun _ _ _ _ _ => Mor.push_bot _, fun _ => .bot _⟩

lemma Live.sup {U V : ∀ w, (D.F w).Cut} (x : D.Live U) (y : D.Live V) :
    D.Live (fun w => U w ⊔ V w) where
  fixed _ _ _ hp le := by dsimp only; rw [Mor.push_sup, x.fixed hp le, y.fixed hp le]
  vis w := (x.vis w).sup (y.vis w)

end Ladder

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
