module

public import OAI.NumberTheory.Transcendence.Groups.VecSpan
public import OAI.NumberTheory.Transcendence.Schanuel.Osculation.IntegralDiagram
public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Transport
import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Differential
import OAI.NumberTheory.Transcendence.Schanuel.Osculation.Connection

/-!
# Finite tests for membership in a moment jet space

Apply the connection criterion to formal parallel transport. After projection to
moments, the constant coefficient lies in the scalar extension of the jet space.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Osculation

open Holonomy Matrix PowerSeries PolyAction

open Groups

variable [ScalarRigidity] {p : Pole} {n m d : ℕ} {K : IntermediateField ℚ ℂ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma transport_detectsScalars (lt : m < n) (z : Coord ι → K) (safe : ∀ i, Safe p (z i)) :
    DetectsScalars m deg (fun c => (drive p n z c).val)
      (fun c => (drive p n z c)⁻¹.val) emptyIx := by
  intro T test
  apply ScalarRigidity.detect (algebraMap K ℂ) p lt (algebraMap K ℂ ∘ z)
  · intro i
    simp only [Safe,Function.comp_apply,← map_ratCast (algebraMap K ℂ) p.a,
      map_ne_zero,ne_eq,(algebraMap K ℂ).injective.eq_iff]
    exact safe i
  intro c w high
  rw [← map_drive _ _ _ _ _ safe, ← map_inv]
  exact test c w high

/-- A finite family of path tests on any vector lifting evaluation in a moment system,
to force that the output at the center projects into the base-changed jet space. -/
theorem finiteTests_momentJet (lt : m < n) (bd : d ≤ n) (y z : ι → K)
    (td : Algebra.trdeg ℚ K < Cardinal.aleph0)
    (safe : ∀ i, Safe p (stem y i)) (e : Ix n ι → K)
    (hit : deRhamMoment ι K bd *ᵥ e = evalVec d z) :
    FiniteTests m (fun c => (drive p n (stem y) c).val) deg (C ∘ e)
      (fun v => deRhamMoment ι ℂ bd *ᵥ v ∈ vecSpan (algebraMap K ℂ) (JetBound.jet d y z m)) := by
  refine (transport_detectsScalars lt _ safe).via_connection (fun _ => Units.mul_inv _) (by simp) td
    (fun D => omega p n (stem y) (D ∘ stem y)) ?_ ?_ e
    (fun k v => deRhamMoment ι K bd *ᵥ v ∈ JetBound.jet d y z k)
    ?_ ?_ ?_
    ((vecSpan (algebraMap K ℂ) (JetBound.jet d y z m)).comap
      (mulVecLin (deRhamMoment ι ℂ bd))) ?_
  · intro c
    refine ⟨omega p n (lines (stem y) c) (C ∘ c), ?_, ?_⟩
    · intro i j h; apply homog_omega; dsimp only; omega
    · rw [derivative_drive,mul_zero,sub_zero]
  · intro c D
    exact ⟨_, fun i j h => by apply homog_omega; dsimp only; omega, coeffDeriv_tensor _ _ _ _ _ safe⟩
  · simp
  · rw [hit]; exact JetBound.evalVec_mem_jet
  · intro k v hv D
    change deRhamMoment _ _ _ *ᵥ (D ∘ v - omega _ _ _ _ *ᵥ v) ∈ _
    rw [deRhamMoment_nabla]
    exact JetBound.nabla_mem_jet hv
  · intro k le v hv
    change deRhamMoment ι ℂ bd *ᵥ vecMap (algebraMap K ℂ) v ∈ vecSpan _ _
    rw [← map_deRhamMoment (algebraMap K ℂ), ← vecMap_mulVec]
    exact mem_vecSpan_of_mem _ (JetBound.jet_mono le hv)

end OAI.NumberTheory.Transcendence.Schanuel.Osculation
