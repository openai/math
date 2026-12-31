module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Threshold
public import OAI.NumberTheory.Langlands.GaloisReciprocity.IsobarProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Simultaneous
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Bridge
import OAI.NumberTheory.Langlands.Param.ArchWeights
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.ParamRoots

/-!
# Height bound at spherical primes

See Part VI lead in Paper 8.
Arbitrary number field.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open _root_.NumberField GlobalLanglandsGroup

/-- Condition at infinity (weight zero, L-algebraic).
State at given angular bound. -/
def BoundedAngles {F : Type} [Field F] [NumberField F] {n : ℕ}
    (π : UCusp F n) (d : ℕ) : Prop :=
  ∀ σ, ∀ a ∈ archWeightsOf π.params.infinite σ, ∃ m : ℤ, |m| ≤ d ∧ a = (2*m, 0)

def SphericalHeight : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) [NeZero n] (π : UCusp F n),
    ∀ d, BoundedAngles π d →
      ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
        ∀ v : FinPlace F, (π.loc v).Spherical →
          (∀ j : ℤ, ((π.satake v).map (· ^ j)).sum ∈ E) ∧
          ∀ x ∈ π.satake v, IsIntegral ℤ ((v.q : ℂ)^d * x) ∧
            weilHeight x ≤ 2*d*Real.log v.q

theorem sphericalHeight_of_threshold [Spine] [IsobarSatake]
    {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] (ht : Threshold T.K) :
    SphericalHeight := by
  have : Retention T.K := ⟨fun P v => (unramified_locFin P v).mp⟩
  intro F _ _ n _ π d ha
  let e := ClosureHom.of (algebraMap ℚ F)
  let I := Isobar.of π
  let P := I.globalParam T.K e
  have hu : P.dual.Unitary := by rw [Param.unitary_dual]; exact I.unitary T.K e
  have h : ∀ σ, ∀ a ∈ P.dual.archWeights σ, ∃ m : ℤ, |m| ≤ d ∧ a = (2*m, 0) := by
    intro σ a h
    have eq : P.dual.archWeights σ = (P.archWeights σ).map (- ·) := by
      simp [Param.archWeights, archWeightsOf, ← Param.dual_comp]
    rw [eq, Multiset.mem_map] at h
    obtain ⟨b, h, rfl⟩ := h
    have hb : b ∈ archWeightsOf π.params.infinite σ := by
      rw [← Isobar.params_of, ParamCorr.params T.K e]
      exact h
    obtain ⟨m, hm, rfl⟩ := ha _ _ hb
    exact ⟨-m, by simpa, by ext <;> simp⟩
  obtain ⟨E, hE, t⟩ := ht _ _ _ _ hu h
  refine ⟨E, hE, fun v hv => ?_⟩
  obtain ⟨hg, read⟩ := reading (K := T.K) (e := e) I v (by simpa [I])
  obtain ⟨z, hz⟩ := nonempty_frobs T.K e v
  rw [← Isobar.satake_of, ← read z hz]
  obtain ⟨b, c⟩ := t v hg z hz
  refine ⟨fun j => ?_, c⟩
  simpa only [← Param.sum_roots, Param.roots_zpow] using b j

end OAI.NumberTheory.Langlands.GaloisReciprocity
