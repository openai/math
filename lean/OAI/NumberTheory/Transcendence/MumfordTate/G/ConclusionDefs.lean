module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs
public import OAI.NumberTheory.Transcendence.Groups.MatrixField
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import OAI.NumberTheory.Transcendence.Groups.Representation.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix MumfordTate Set

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

/-- Points satisfying all polynomial relations over the specified
field. Coordinates: entries and inverse entries. -/
def relationLocus (F : Type) [Field F] [Algebra F ℂ]
    (s : Set (GL n ℂ)) : Set (GL n ℂ) :=
  {g | ∀ p ∈ GLRelations F s, MvPolynomial.aeval (glEntries g) p = 0}

/-- Same, for the ℓ-adics via the embedding used for `X.rho`. -/
def relationLocusAdic (ℓ : Nat.Primes) (s : Set (GL n ℂ)) : Set (GL n ℂ) :=
  letI := (Arith.Local.stdEmb ℓ).toAlgebra
  relationLocus ℚ_[ℓ] s

variable (X : Sys K n)

/-- Algebraic part (over ℚ) of the period field. -/
def componentField : IntermediateField ℚ ℂ :=
  (matrixField K X.P).restrictScalars ℚ ⊓ qbar

lemma le_componentField [NumberField K] : K ≤ X.componentField := by
  refine le_inf ?_ (nf_le_qbar K)
  intro x hx
  exact (matrixField K X.P).algebraMap_mem ⟨x, hx⟩

/-- Actual connected component of a point of the group. -/
def componentOf (g : GL n ℂ) : Set (GL n ℂ) :=
  @connectedComponentIn _ (zariski _) X.group g

/-- The stronger component and field statements. -/
structure ComponentComparison : Prop where
  component {g} (hg : g ∈ X.group) :
    X.componentOf g = {h | g⁻¹ * h ∈ X.mt RI.hod}
  component_over_Q {g} (hg : g ∈ X.group) :
    relationLocus ℚ (X.componentOf g) = X.componentOf g
  group_over_Q : relationLocus ℚ X.group = SetLike.coe X.group
  monodromy_closure (ℓ) : zClosure (range (X.rho ℓ)) = SetLike.coe X.group
  monodromy_closure_adic (ℓ) :
    relationLocusAdic ℓ (range (X.rho ℓ)) = SetLike.coe X.group
  same_component (ℓ ℓ' σ) : X.rho ℓ' σ ∈ X.componentOf (X.rho ℓ σ)
  hits_component {g} (hg : g ∈ X.group) (ℓ) : ∃ σ, X.rho ℓ σ ∈ X.componentOf g
  kernel (ℓ σ) :
    X.rho ℓ σ ∈ X.mt RI.hod ↔ σ.val ∈ GK X.componentField
  numberField : NumberField X.componentField
  fixed_field (ℓ) (x : qbar) :
    (x : ℂ) ∈ X.componentField ↔
      ∀ σ, X.rho ℓ σ ∈ X.mt RI.hod → σ.val x = x

/-- The statements on the two torsors. -/
structure TorsorComparison : Prop where
  locus : zClosureOver K {X.P} = relationLocus K {X.P}
  generic : zClosureOver K {X.P} = {q | X.P⁻¹ * q ∈ X.group}
  locus_qbar : zClosureOver qbar {X.P} = relationLocus qbar {X.P}
  generic_qbar : zClosureOver qbar {X.P} = {q | X.P⁻¹ * q ∈ X.mt RI.hod}
  component :
    @connectedComponentIn _ (zariski _) (zClosureOver K {X.P}) X.P =
      zClosureOver qbar {X.P}
  pp_mem (p ι) : X.pp p ι ∈ zClosureOver qbar {X.P}
  trdeg : Algebra.trdeg K (matrixField K X.P) = zdim (SetLike.coe (X.mt RI.hod))
  trdeg_qbar :
    Algebra.trdeg qbar (matrixField qbar X.P) = zdim (SetLike.coe (X.mt RI.hod))

/-- Hodge vector tests and absolute comparison in one system.
Here M will be its actual mixed Hodge structure. -/
structure VectorTests (M : MHS n) (v : n → ℂ) : Prop where
  algebraic (hv : IsRationalPoint ℚ v) :
    M.IsHodge v ↔ IsRationalPoint qbar (X.P.val *ᵥ v)
  finite_orbit (hv : IsRationalPoint ℚ v) (ℓ) :
    M.IsHodge v ↔ (range fun σ => (X.rho ℓ σ).val *ᵥ v).Finite
  fixed (hv : M.IsHodge v) (ℓ σ) (h : σ.val ∈ GK X.componentField) :
    (X.rho ℓ σ).val *ᵥ v = v
  over (hv : M.IsHodge v) :
    IsRationalPoint X.componentField (X.P.val *ᵥ v)
  pp (hv : M.IsHodge v) (p ι) :
    (X.pp p ι).val *ᵥ v = X.P.val *ᵥ v

/-- Endomorphism tests. -/
structure EndomorphismTests (M : MHS n) (f : Matrix n n ℂ) : Prop where
  algebraic (hf : IsRationalPoint ℚ f) :
    M.IsHom M f ↔ IsRationalPoint qbar (X.dR X f)
  open_subgroup (hf : IsRationalPoint ℚ f) (ℓ) :
    M.IsHom M f ↔ ∃ H : Subgroup (GK K), IsOpen (H : Set (GK K)) ∧
      ∀ σ ∈ H, f * (X.rho ℓ σ).val = (X.rho ℓ σ).val * f

variable [NumberField K]

/-- Subspace tests. -/
structure SubspaceTests (M : MHS n) (U : Submodule ℂ (n → ℂ)) : Prop where
  stable (hU : DefinedOver ℚ (SetLike.coe U)) (ℓ)
      (h : ∀ σ, MatStable (X.rho ℓ σ).val U) :
    X.IsSub U
  algebraic (hU : DefinedOver ℚ (SetLike.coe U)) :
    M.IsSub U ↔ DefinedOver qbar (SetLike.coe (X.dRSub U))
  finite_orbit (hU : DefinedOver ℚ (SetLike.coe U)) (ℓ) :
    M.IsSub U ↔ (range fun σ => U.map (X.rho ℓ σ).val.mulVecLin).Finite
  descends (hU : M.IsSub U) : (X.base X.le_componentField).IsSub U
  pp (hU : M.IsSub U) (p ι) :
    U.map (X.pp p ι).val.mulVecLin = X.dRSub U

/-- Comparison conclusions on an individual system.
Here `HasMHS` is used with existence (already in `Comparison`). -/
structure ComparisonResults : Prop extends X.Comparison where
  components : X.ComponentComparison
  period : X.TorsorComparison
  vectors {M} (h : X.HasMHS RI.hod M) (v) : X.VectorTests M v
  subspaces {M} (h : X.HasMHS RI.hod M) (U) : X.SubspaceTests M U
  endomorphisms {M} (h : X.HasMHS RI.hod M) (f) : X.EndomorphismTests M f
  semisimple (w) (hw : X.PureWeight RI.hod w) (ℓ) :
    (toRep (etale.rhoAdicHom ℓ).toMonoidHom).IsSemisimpleRepresentation

end OAI.NumberTheory.Transcendence.Groups.RSys
