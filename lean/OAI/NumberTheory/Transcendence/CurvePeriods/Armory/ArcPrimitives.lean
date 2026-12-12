module

public import OAI.NumberTheory.Transcendence.Arc.Basic
public import OAI.NumberTheory.Transcendence.CurvePeriods.Armory.Defs
public import OAI.NumberTheory.Transcendence.CurvePeriods.RootI
public import OAI.NumberTheory.Transcendence.Curves.PeriodDefs

/-!
# Arc primitives (paper 6)

Primitive comparisons with the arc property for their loops.
`ArcPrimitivesGenerate` is the target for the geometric source
of these comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open NumberField Arith Arc Matrix

variable {K : Type} [Field K] [NumberField K]
variable {d : Type} [Fintype d] [DecidableEq d]
variable (i : RootI K) (A : Arm K d) (v : InfinitePlace K)

namespace Arm

def embedded : IntermediateField ℚ ℂ :=
  (i.embedding v).toRatAlgHom.fieldRange

instance : NumberField (embedded i v) :=
  .of_ringEquiv K _ (AlgEquiv.ofInjective _ (i.embedding v).toRatAlgHom.injective).toRingEquiv

def endpoint : Endpoint d where
  period σ := (A.cmp.unit (i.move v (emb σ))).unit
  orient σ n _ := (A.orient_unit v (emb σ) n).unit

def transition (g : GL d ℤ) : Transition d where
  K := embedded i v
  valid σ := RootI.Good (emb σ)
  grade := A.grade
  src := A.endpoint i v
  dst := A.endpoint i v
  delta := 0
  target := g
  moves σ := {g' | g'.val ∈ A.loop (i.move v (emb σ))}

variable (σ : GQ)

lemma endpoint_period :
    ((A.endpoint i v).period σ).val = A.cmp.mat (i.move v (emb σ)) := rfl

lemma endpoint_orient (n : ℕ) [NeZero n] :
    ((A.endpoint i v).orient σ n).val = A.orient v (emb σ) n := rfl

lemma transition_dR (g g' : GL d ℤ) :
    ((A.transition i v g).dR σ g').val =
      A.cmp.mat (i.move v (emb σ)) * g'.val.map (Int.castRingHom ℂ) *
        (A.cmp.mat (i.move v (emb σ)))⁻¹ := by
  rw [← endpoint_period]
  simp [Transition.dR, transition]

lemma transition_step (g g' : GL d ℤ) (n : ℕ) [NeZero n] :
    ((A.transition i v g).step σ n g').val =
      (A.orient v (emb σ) n)⁻¹ * g'.val.map (Int.castRingHom _) *
        A.orient v (emb σ) n := by
  rw [← endpoint_orient (i := i)]
  simp [Transition.step, transition]

instance (g : GL d ℤ) : NumberField (A.transition i v g).K :=
  inferInstanceAs (NumberField (embedded i v))

end Arm

/-- Arms with the arc property. -/
def ArcPrimitives : ArmClass where
  mem i d _ _ A :=
    ∀ {v} {g : GL d ℤ}, g.val ∈ A.loop v → Available (A.transition i v g) False

/-- These suffice, up to extension of the base, to generate the period field. -/
def ArcPrimitivesGenerate : Prop :=
  Curves.periodField ≤ IntermediateField.adjoin qbar {z | Generates ArcPrimitives z}

end OAI.NumberTheory.Transcendence.CurvePeriods
