module

public import OAI.NumberTheory.Langlands.Avg
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Bank

/-!
# An averaged weight exists
-/

public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticShtukas.Mizzle

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p}

lemma convexBank : Convex ℝ {w | l.Bank w} :=
  (l.bank.restrictScalars ℝ).convex


lemma exists_avg [HaveLocale] {w : l.Weight} {Ω : Puddle S}
    (pos : 0 < (Offset.Haar S.n F S.b).real Ω) (bw : l.Bank w)
    {f : Offset S.n F → l.Weight}
    (ct : ContinuousOn f (closure (Ω : Set _)))
    (mem : ∀ x ∈ Ω, l.Bank (f x))
    (send : ∀ x ∈ Ω, ∀ d, (f x).val d = w.val (l.geometry.shift d x)) :
    ∃ v, Mean Ω f v ∧ l.Avg Ω w v := by
  obtain ⟨v,bv,m⟩ := Mean.exists_in pos ct convexBank l.isComplete_bank mem
  exact ⟨v,m,bw,bv,f,ct,mem,send,m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
