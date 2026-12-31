module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Season
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Focus

/-!
# Density for the visibility wages

For use with `Mountain.Cargo.upgrade`. No price assumptions needed
on focus set for this density argument.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticShtukas Mountain MGL
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  (l : S.Scope p) [HaveLocale]

lemma summer_density (A : Set (AutoSpace S.n F)) (V : Set (Offset S.n F)) :
    (l.summer A V).ok ∩ (l.summer A V).light ⊆
      closure ((l.summer A V).ok ∩ (Submodule.span ℝ
        ((l.summer A V).ok ∩ (l.season A V).light) : Set _)) := by
  rintro w ⟨h,f⟩
  have hw : w ∈ closure (Submodule.span ℝ {v | l.Display A v} : Set _) :=
    Bank.exhibit h f
  apply closure_mono _ hw
  apply Set.subset_inter
  · show Submodule.span ℝ {v | l.Display A v} ≤ l.bank.restrictScalars ℝ
    exact Submodule.span_le.mpr fun v h => Display.bank h
  · exact Submodule.span_mono fun v h => ⟨Display.bank h, h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
