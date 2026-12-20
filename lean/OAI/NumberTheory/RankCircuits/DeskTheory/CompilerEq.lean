module

public import OAI.NumberTheory.RankCircuits.WCompiler
import all OAI.NumberTheory.RankCircuits.WCompiler

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open Spectrum

lemma compile_eq {S : Scene} {p : Nat.Primes} {α : Type}
    (l : WLabel S) (f : α → Ainf p) (j : ℤ) (c h d : ℝ) :
    l.compile f j c h d = (Multiset.range l.k).map (l.test f j c h d) := by unfold WLabel.compile; rfl

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
