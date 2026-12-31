module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Correspondence
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Read
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec.FormalClosure
import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.Explicit.Uniqueness
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveComponent.Result
import OAI.NumberTheory.Langlands.Intrinsic
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Forward
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.ReadProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Complement
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Conductor
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Arch
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Transports
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.RecoverProof

/-! Intrinsic recovery of local identifications. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

open FundamentalCurve HeckeLFunctions

open Recovery
attribute [local instance] enoughParam genuine

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]

/-- Integrality used for the first-trace criterion; also gives the lower
bound for `FlowModes.conductor`. -/
theorem conductor {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (X : URep.Class (ZF T.K ι)) :
    ∃ n : ℕ, X.euler.conductor = n := by
  have := weakRec T
  exact conductor_nat T.K _

theorem recovered : Recovered T.K := by
  have := EnoughSpectra.proved
  have := HaveComponent.proved
  have := Explicit.uniqueness
  have := finiteLLC
  have ht (X : URep.Class (RZ T.K)) (hs : X.Simple) (hm : Moving X) :
      ∃ D, Recovers X D :=
    recover X EnoughSpectra.analytic hs hm (conductor T _ _)
  have hf {v : FinPlace ℚ} (P : Prolong T.K (.id ℚ) v) : FiniteRecovery P := by
    have := ScRec.formal v.Comp
    exact finiteRecovery P (forward T) (main T _ _) Closure.st
  have ha v : ArchRecovery T.K qi v :=
    archRecovery _ _ _ (labels _ _ (forward T)) GField.exists_i
  have hg := guesses ht hf ha
  exact {
    abv x a := by
      constructor
      · rintro rfl
        exact ⟨⟨_, fun _ => (x.rational_abv _).symm⟩, fun _ hz => PlacePt.abv_gal hz⟩
      · rintro ⟨⟨_,hv⟩,ha'⟩
        exact PlacePt.abv_unique hv ha'
    labels ι := labels _ ι (forward T)
    traces := ht
    finite := hf
    arch := ha
    transports _ _ _ _ _ := transports
    guesses := hg
    read ι :=
      readout hf ha hg ι (restriction ..) (.incl _ ι rfl) (transports _)
  }

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure
