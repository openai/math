module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Result
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.JointBlockDefs

/-!
# Vocabulary for products

See `Joint.Statement`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint

open Exponential.Siegel Matrix Groups
open scoped Matrix.Norms.Elementwise

variable {I : Type} [Fintype I] [DecidableEq I]

open AlgebraicGeometry CategoryTheory

/-! ### Tuple MT and tuple version of `OrbitResult` -/

variable {n : I → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {g : I → ℕ} {ι : I → Type}

/-- Tuple Mumford–Tate group. -/
def tupleMT (x : ∀ i, HMap (n i)) : Subgroup (∀ i, GL (n i) ℂ) :=
  zSubgroupClosureOver ℚ (Set.range (fun (s : Deligne) i => x i s))

variable {r : ℕ}

def TupleAdmissible (a : ∀ i, GL (Idx (g i)) ℂ) (j : ∀ i, FlagJet (g i) (ι i) r) :
    Prop :=
  ∀ i, Flags.Admissible (a i) (j i)

def tupleAct (a : ∀ i, GL (Idx (g i)) ℂ) (j : ∀ i, FlagJet (g i) (ι i) r) :
    ∀ i, FlagJet (g i) (ι i) r :=
  fun i => Flags.act (a i) (j i)

/-- Tuple orbit in the tuple of charts specified by a. -/
def tupleOrbit (a : ∀ i, GL (Idx (g i)) ℂ) (M : Subgroup (∀ i, GL (Idx (g i)) ℂ))
    (j : ∀ i, FlagJet (g i) (ι i) r) : Set (∀ i, FlagJet (g i) (ι i) r) :=
  {y | ∃ h ∈ M, TupleAdmissible (a * h) j ∧ tupleAct (a * h) j = y}

/-- Joint field of jet coefficients. -/
def tupleField (j : ∀ i, FlagJet (g i) (ι i) r) : IntermediateField qbar ℂ :=
  ⨆ i, jetField (j i)

structure TupleOrbitResult (E : IntermediateField qbar ℂ)
    (M : Subgroup (∀ i, GL (Idx (g i)) ℂ)) (j : ∀ i, FlagJet (g i) (ι i) r) : Prop where
  locallyClosed (a) : @IsLocallyClosed _ (zariski _) (tupleOrbit a M j)
  defined (a) : IsRationalPoint qbar a → DefinedOver qbar (tupleOrbit a M j)
  generic (a) : IsRationalPoint qbar a → (tupleOrbit a M j).Nonempty →
    TupleAdmissible a j ∧ tupleOrbit a M j ⊆ zClosureOver E {tupleAct a j}
  field_eq (a) : IsRationalPoint qbar a → TupleAdmissible a j →
    tupleField (tupleAct a j) = tupleField j

def tupleKernel (M : Subgroup (∀ i, GL (Idx (g i)) ℂ))
    (H : ∀ i, Subgroup (GL (Idx (g i)) ℂ)) (τ : ∀ i, Mat (g i)) :
    Set (∀ i, GL (Idx (g i)) ℂ) :=
  {m | m ∈ M ∧ ∀ i h, h ∈ H i → Flags.Fixes (h⁻¹ * m i * h) (τ i)}

/-! ### Family of inputs -/

/-- Bundled `Theorem` setup at a chosen inverse branch. -/
structure Setup where
  n : Type
  [finite : Fintype n]
  [dec : DecidableEq n]
  G : Subgroup (GL n ℂ)
  x : HMap n
  g : ℕ
  A : Adapter G x g
  Γ : Subgroup G
  arithmetic : Arithmetic Γ
  free : ActionFree G x Γ
  S : Var
  u : Dom A.D → pts S
  model : Model A.D (A.level Γ) S u
  τ : Dom A.D
  arith : Arith (u τ)
  ι : Type
  [finite' : Fintype ι]
  y : pts S → ι → ℂ
  localCoord : LocalCoord (u τ) y
  f : (ι → ℂ) → Dom A.D
  branch : Branch τ (y ∘ u) f

attribute [instance] Setup.finite Setup.dec Setup.finite'

variable (F : I → Setup)

abbrev genera : I → ℕ := fun i => (F i).g
abbrev taus : ∀ i, Mat (genera F i) := fun i => (F i).τ.val

abbrev tupleJets (r : ℕ) : ∀ i, FlagJet (F i).g (F i).ι r :=
  fun i => invJet (F i).f r

def origMT : Subgroup (∀ i, GL (F i).n ℂ) :=
  tupleMT (fun i => ((F i).A.ident (F i).τ).val)

def jointMT : Subgroup (∀ i, GL (Idx (F i).g) ℂ) :=
  tupleMT (fun i => symH (F i).τ.val)

/-- Product minimum special dimension. See `JointTheorem.d_eq`. -/
def jointD : ℕ := mtDim (tauSum (taus F))

/-- Dimension of the effective joint MT action
on the product of the compact duals. -/
def jointE : ℕ :=
  zdim (jointMT F : Set (∀ i, GL (Idx (F i).g) ℂ)) -
    zdim (tupleKernel (jointMT F) (fun i => (F i).A.H) (taus F))

/-- Joint assertion, over E. -/
structure FamilyResult (E : IntermediateField qbar ℂ) : Prop where
  orbit (r : ℕ) : TupleOrbitResult E (jointMT F) (tupleJets F r)
  tower : Tower E (jointD F) (jointE F) (fun r => tupleField (tupleJets F r))

/-! ### Product datum, level and model -/

abbrev prodIndex := Σ i, (F i).n

abbrev prodGroup : Subgroup (GL (prodIndex F) ℂ) :=
  blockGroup (.refl _) (fun i => (F i).G)

abbrev prodMap : HMap (prodIndex F) :=
  blockH (.refl _) (fun i => (F i).x)

abbrev prodLevel : Subgroup (prodGroup F) :=
  blockLevel (.refl _) (fun i => (F i).G) (fun i => (F i).Γ)

abbrev ProdAdapter := Adapter (prodGroup F) (prodMap F) (genus (genera F))

abbrev prodCoords {S : Var} (p : ∀ i, S ⟶ (F i).S) :
    pts S → (Σ i, (F i).ι) → ℂ :=
  fun s ij => (F ij.1).y ((p ij.1).pt s) ij.2

abbrev prodBranch {A : ProdAdapter F}
    (sum : (∀ i, Dom (F i).A.D) ≃ₜ Dom A.D) :
    ((Σ i, (F i).ι) → ℂ) → Dom A.D :=
  fun w => sum (fun i => (F i).f (fun j => w ⟨i, j⟩))

open Limits in
/-- Setup for the product. -/
structure Product where
  A : ProdAdapter F
  sum : (∀ i, Dom (F i).A.D) ≃ₜ Dom A.D
  sum_val (t) : (sum t).val = tauSum (g := genera F) (fun i => (t i).val)
  ident_sum (t) : (A.ident (sum t)).val =
    blockH (.refl _) (fun i => ((F i).A.ident (t i)).val)
  arithmetic : Arithmetic (prodLevel F)
  free : ActionFree (prodGroup F) (prodMap F) (prodLevel F)
  S : Var
  p : ∀ i, S ⟶ (F i).S
  isLimit : IsLimit (WidePullbackCone.mk (f := fun i => (F i).S.π)
    S.π (fun i => (p i).hom) (fun i => (p i).over))
  u : Dom A.D → pts S
  proj_sum (t) (i) : (p i).pt (u (sum t)) = (F i).u (t i)
  model : Model A.D (A.level (prodLevel F)) S u
  arith : Arith (u (sum (fun i => (F i).τ)))
  localCoord : LocalCoord (u (sum (fun i => (F i).τ))) (prodCoords F p)
  branch : Branch (sum (fun i => (F i).τ)) (prodCoords F p ∘ u)
    (prodBranch F (A := A) sum)

abbrev Product.point {F : I → Setup} (P : Product F) : Dom P.A.D :=
  P.sum (fun i => (F i).τ)

/-- The two realizations of the tuple MT group have the same projection
to the product of the common central quotients. -/
structure JointMatch : Prop where
  orig (a) : a ∈ origMT F → ∀ i, a i ∈ (F i).G
  sym (b) : b ∈ jointMT F → ∀ i, b i ∈ (F i).A.H
  image_eq :
    (fun a i => (F i).A.M.left.proj (a i)) '' (origMT F : Set (∀ i, GL (F i).n ℂ)) =
    (fun b i => (F i).A.M.right.proj (b i)) '' (jointMT F : Set (∀ i, GL (Idx (F i).g) ℂ))

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint
