module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ArchPressure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Weak
public import OAI.NumberTheory.Langlands.FRep.HT

/-!
# Field tests

Factory and plain (unmarked) two-list inequality on global geometric
representations. On rational and ℓ-split imaginary quadratic fields the
ground conditions will follow from WeakBase.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open GlobalLanglandsGroup

variable [PeriodRings]
  (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : QpBar ℓ ≃+* ℂ)

/-- Geometric of weight zero at ι. -/
structure Cool (X : FRep (QpBar ℓ) (AbsGal F)) : Prop where
  geom : X.Geometric
  wt : X.HasWeight ι 0

/-- A base for field tests. -/
structure Ground : Prop where
  normal : (fieldMask e).toSubgroup.Normal
  split : Split (fieldMask e) ℓ
  lift {X : FRep (QpBar ℓ) (AbsGal F)} : Cool ι X → Liftable K e ι X

variable {e ι}

namespace ProbeData

/-- A global recipe for a field test. -/
structure Seed (d : ProbeData ι (fieldMask e)) (X : d.I ⊕ d.J → FRep (QpBar ℓ) (AbsGal F)) :
    Prop where
  rep i : d.V i = fieldMask.view e (X i)
  cool i : Cool ι (X i)
  simple i : (X i).Simple
  lc_x : IsLocallyConstant d.x
  lc_y : IsLocallyConstant d.y
  cm_x g i : d.x g i ∈ maximalCM ℂ
  cm_y g j : d.y g j ∈ maximalCM ℂ
  unit_x g : ∑ i, ‖d.x g i‖ ^ 2 = 1
  unit_y g : ∑ j, ‖d.y g j‖ ^ 2 = 1
  chord_invar {c : fieldMask e} : Chord c → d.Invar c
  chord {c : fieldMask e} :
    Chord c → ∀ g, d.Incidence g g (fun i => ι ((d.V i).char c))
  interval τ : ∃ b : ℤ, ∀ i, ∀ a ∈ (X i).ht τ, b - d.k ≤ a ∧ a ≤ b
  profile : d.sharp = true → ∀ τ a g, d.Incidence g g (fun i => ((X i).ht τ).count a)

end ProbeData

class Plant [Stabilizers K] : Prop where
  primed {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
      {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
      {d : ProbeData ι (fieldMask e)} {X : d.I ⊕ d.J → FRep (QpBar ℓ) (AbsGal F)} :
    Ground K e ι → d.Seed X → d.Primed (fun i => aut K e ι (X i))

variable (e ι)

/-- Two objects comparable on a grid of width k (translations per label τ). -/
structure FaceOff (k : ℕ) (X Y : FRep (QpBar ℓ) (AbsGal F)) : Prop where
  left : Cool ι X
  right : Cool ι Y
  chord {c : fieldMask e} : Chord c →
    X.char (fieldMask.toAbs e c) = Y.char (fieldMask.toAbs e c)
  ht : X.ht = Y.ht
  interval τ : ∃ b : ℤ, ∀ a ∈ X.ht τ, b - k ≤ a ∧ a ≤ b

class FaceBound : Prop where
  bound {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
      {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {k : ℕ}
      {X Y : FRep (QpBar ℓ) (AbsGal F)} :
    Ground K e ι → FaceOff e ι k X Y →
    score (aut K e ι X * (aut K e ι Y).dual) ≤ (X.dim : ℝ) ^ 2 * rate k true

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
