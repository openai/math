module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.DegreeDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.CocharDefs
import OAI.NumberTheory.Transcendence.Groups.Affine.Twist

/-!
# Degree for arbitrary Hodge cocharacter
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Degree

open Groups Matrix

variable {n : Type} [DecidableEq n] [Fintype n] {X : HSys n} {d : ℕ} {p : Poly n}

/-- Use any Hodge cocharacter. -/
lemma Bound.splitting (bound : Bound X d p)
    (cochar : CocharacterClass) (hX : X.IsMHS id)
    {μ : ℂˣ →* GL n ℂ} (hμ : ∀ t, μ t ∈ X.mt id)
    (splits : GrSplitting (X.F id) μ)
    {g h} (hg : g ∈ X.mt id) (hh : h ∈ X.mt id) (σ : GalC) :
    HasDegree (fun t => read X (g * twist σ (μ (twist σ.symm t)) * h) p) d := by
  obtain ⟨μ', he, -, unique⟩ := cochar X id hX
  obtain ⟨a, ha, hm⟩ := unique μ hμ splits
  have ht : twist σ a ∈ X.mt id := X.definedOver_mt id σ (.rat σ) ha
  convert bound _ (mul_mem hg ht) _ (mul_mem (inv_mem ht) hh) σ using 1
  simp [hm, nu, twist_mul, twist_inv, mul_assoc, ← he]

end OAI.NumberTheory.Transcendence.KZ.Degree
