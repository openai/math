module

public import OAI.NumberTheory.Transcendence.Arcs.T.Branch
public import OAI.NumberTheory.Transcendence.Arcs.T.Law
public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arcs.Surface.Realization

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.T

open SL2 Set MeasureTheory Surface

namespace Cone

/-- Period condition in coordinates. -/
def Over (C : Cone) (E : IntermediateField qbar ℂ) (x : C.X) : Prop :=
  ∀ j, C.p x j ∈ E

instance (C : Cone) [C.Metrical] (L : Subgroup C.Γ) : IsIsometricSMul L C.Y :=
  ⟨fun γ => isometry_smul _ γ.val⟩

variable {ι : Type} [Fintype ι]

/-- The expanding arcs conclusion for a tuple in presentations. -/
structure Conclusion (C : ι → Cone) [∀ i, (C i).Metrical]
    (L : ∀ i, Subgroup (C i).Γ)
    (x : ∀ i, (C i).Y)
    (h : ι → G) : Prop where
  settled (i) : (C i).Settled (L i) (x i)
  strata
    (m : ∀ i, Measure ((C i).Space (L i)))
    (hm : ∀ i, (C i).IsAffine (L i) ((C i).forget (L i) (x i)) (m i)) :
    ArcsLaw dist
      (fun i => h i • (C i).forget (L i) (x i))
      (Measure.pi m)
  normalization
    (B : ∀ i, (C i).Branch (L i) (x i))
    (μ : ∀ i, Measure (B i).Normal)
    (hμ : ∀ i, (B i).Affine (μ i)) :
    ArcsLaw (maxDist (fun i => (B i).pathDist))
      (fun i => h i • (B i).point)
      (Measure.pi μ)

end Cone

/-- All profiles that admit a translation surface. -/
abbrev Profiles := {B : Profile // Nonempty (Raw B)}

/-- Presentations for all the surface strata, with AGY metrics. -/
structure Presentations where
  C : Profiles → Cone
  metrical (B) : (C B).Metrical
  realize (B) : Realization B.val (C B)
  periods_iff (B) (α : Raw B.val) (E) :
    (C B).Over E ((realize B).q α) ↔
      ∀ x ∈ B.val.marks, ∀ y ∈ B.val.marks, ∀ p : Curves.πpath x y, α.c.ev p ∈ E

attribute [instance] Presentations.metrical

/-- Allowed twists. We make both "in particular" special cases
explicit in order not to leave any part of their verification
(e.g. rotation-exponential formulas) implicit. -/
def AllowedTwists {ι : Type} (realAllowed : Prop) (h : ι → G) : Prop :=
  Twisted realAllowed h ∨
  (∃ θ : ι → ℝ, Function.Injective θ ∧ (∀ i, IsAlgebraic ℚ (θ i)) ∧ (∀ i, h i = rot (θ i))) ∨
  (realAllowed ∧
   ∃ t : ι → ℝ, Function.Injective t ∧ (∀ i, IsAlgebraic ℚ (t i)) ∧ (∀ i, h i = geoExp (t i)))

/-- The full arc theorem for the indicated arithmetic field. -/
def Presentations.Theorem (P : Presentations)
    (realAllowed : Prop) (E : IntermediateField qbar ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (B : ι → Profiles)
    (L : ∀ i, Subgroup (P.C (B i)).Γ) (_ : ∀ i, (L i).FiniteIndex)
    (x : ∀ i, (P.C (B i)).Y),
    (∀ i, (P.C (B i)).Over E (x i)) →
    ∀ h : ι → G, AllowedTwists realAllowed h →
      Cone.Conclusion (fun i => P.C (B i)) L x h

end OAI.NumberTheory.Transcendence.Arcs.T
