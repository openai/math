module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.ClosedEnergy

/-!
# Which term goes where under the covering convention

*Arithmetic estimates*: pin for "its integral ... agrees with the covering convention".

On any triangle surface which is closed. Finite-monodromy field,
trivialized on a finite holomorphic covering
(`GeometricSystem` as in the covering convention).
Expense agrees: total cost divided by degree.
Here there's even agreement at the level of *both*
Dirichlet and signed contributions.
The field of course uses an invariant primitive;
upstairs we allow a different primitive.

For this comparison one needs the terms defined:
regularity upstairs (given a triangle structure).
So we include that in the case of an actual covering
we can always use the lifted triangles.
For branched coverings we include the smoothly Lipschitz case:
upstairs map is smoothly Lipschitz too (thus can just use
a triangulation as usual).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

open MeshCosts MeshGluing
universe u

section
variable {S U : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace U] [ChartedSpace ℂ U] {q : U → S}
  {X : Type u} [MetricSpace X] [WSpace X]
  {ρ : deck q →* (X ≃ᵢ X)}

/-- The transported map upstairs, on v.T. -/
def Bears (v : GeometricSystem ρ) (f : U → X) (F : v.T → X) : Prop :=
  ∀ t x, v.b t = q x → F t = v.frame t x (f x)

variable [Space X]

/-- Computation by covering: even energy and signed term. -/
structure CoverFormulaLaw
    {ι : Type} (M : Mesh ι) (g : Cloth ι)
    (p : ι → ℂ → S) (ℓ : ι → ℂ → U)
    (f : U → X) (L : ℝ≥0)
    (v : GeometricSystem ρ) : Prop where
  pos : 0 < fiberDegree v.b
  exists_bears : ∃ F, Bears v f F
  total {F} (hF : Bears v f F) :
    Hold F ∧ bounty ρ f = cost F / fiberDegree v.b
  /-- Divided signed and Dirichlet terms agree. -/
  divide {F} (hF : Bears v f F)
      {ι' : Type} [Finite ι'] {N : Mesh ι'} {g' : Cloth ι'} {p' : ι' → ℂ → v.T}
      (hp' : N.Realizes g' p')
      {L'} (hlip : FaceLip L' (fun j => F ∘ p' j)) :
    charge g (branchFace f ℓ) = charge g' (fun j => F ∘ p' j) / fiberDegree v.b ∧
      ∀ {B C : Form X}, B.Valid → (∀ γ, B.MapsTo B (ρ γ)) → C.Valid →
        signed B M (branchFace f ℓ) = signed C N (fun j => F ∘ p' j) / fiberDegree v.b
  /-- Lifted triangles suffice, for unramified. -/
  lift (h : IsCoveringMap v.b) :
    ∃ (N : Mesh (ι × Fin (fiberDegree v.b))), ∃ p',
      N.Realizes (g ∘ Prod.fst) p' ∧ Sheets p v.b p' ∧
      ∀ F, Bears v f F → FaceLip L (fun j => F ∘ p' j)
  /-- For smooth setting, even ramified. -/
  smooth (h : Lip f) {F} (hF : Bears v f F) : Lip F

end

structure CoverFormula : Prop where
  law
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {q : U → S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {ρ : deck q →* (X ≃ᵢ X)} (h : RegularMonodromy ρ)
      {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} {ℓ : ι → ℂ → U}
      (hp : M.Realizes g p) (hl : Lifts p q ℓ)
      {f : U → X} (hf : Equivariant ρ f)
      {L} (hlip : FaceLip L (branchFace f ℓ)) (v : GeometricSystem ρ) :
    CoverFormulaLaw M g p ℓ f L v

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
