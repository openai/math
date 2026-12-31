module

public import OAI.NumberTheory.Langlands.HaveRowPoisson.RowPoissonAPI
import OAI.NumberTheory.Langlands.Adele.GlobalStdCharacter
import OAI.NumberTheory.Langlands.AddCharacter.FourierInversion
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.UltraSB
import OAI.NumberTheory.Langlands.PlacesLocal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A row test detecting the global residue
-/

public section

namespace OAI.NumberTheory.Langlands.RS

open Filter

-- Adapted from RS.SelfCoupling.
private lemma bump {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ f : E → ℂ, IsLocalSB f ∧ f 0 = 1 := by
  let g : ContDiffBump (0:E) := ⟨1,2, by norm_num, by norm_num⟩
  have hc : HasCompactSupport (fun y => (g y : ℂ)) :=
    g.hasCompactSupport.comp_left (show (↑(0:ℝ) : ℂ) = 0 by simp)
  refine ⟨fun y => g y, isLocalSB_iff_of_real.mpr ⟨hc.toSchwartzMap ?_, rfl⟩, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp g.contDiff
  · simp [show g 0 = 1 from g.eventuallyEq_one.self_of_nhds]

lemma residue_row (F : Type) [Field F] [NumberField F] [HaveRowPoisson F] (n : ℕ) :
    ∃ Φ : ∀ v : Place F, (Fin n → v.Comp) → ℂ, IsPureSB Φ ∧
      Adele.tensor (fun v => (stdCharacter v.Comp).fourierVec (Φ v)) 0 ≠ 0 := by
  choose f hf h0 using fun v : NumberField.InfinitePlace F =>
    bump (E := Fin n → (Place.infinite v).Comp)
  let T (v : FinPlace F) := {y : Fin n → v.toPlace.Comp | ∀ i, y i ∈ v.toPlace.ring}
  let Φ : ∀ v : Place F, (Fin n → v.Comp) → ℂ
    | .infinite v => f v
    | .finite v => (T v).indicator 1
  have h : IsPureSB Φ := by
    refine ⟨?_, Place.eventually_iff_finite.mpr (Eventually.of_forall (fun _ => rfl))⟩
    rintro (v|v)
    · have hc : IsCompact (T v) := isCompact_pi_infinite (fun _ => integers.isCompact v.Comp)
      have ho : IsOpen (T v) := by
        simp only [T, Set.ofPred_forall]
        exact isOpen_iInter_of_finite (fun i => v.toPlace.isOpen_ring.preimage (continuous_apply i))
      exact IsLocalSB.indicator ho hc _
    · exact hf v
  have h1 : ∀ v, Φ v 0 = 1 := by
    rintro (v|v)
    · exact Set.indicator_of_mem (show 0 ∈ T v from fun _ => v.toPlace.ring.zero_mem) _
    · exact h0 v
  refine ⟨_, HaveRowPoisson.fourier (Adele.stdCharacter_isGlobal F) h, ?_⟩
  unfold Adele.tensor
  have vz (v : Place F) : Adele.vec (ι := Fin n) v 0 = 0 := rfl
  simp [vz, Adele.stdCharacter_loc, AddCharacter.fourierVec_twice
    (stdCharacter_ne_one _) (h.isLocalSB _), h1]

end OAI.NumberTheory.Langlands.RS
