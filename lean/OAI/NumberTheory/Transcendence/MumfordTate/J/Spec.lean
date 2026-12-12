module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Components
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageDefs

/-! # Exact adelic image: theorem J signature

We formulate the theorem of paper 1, §J (label thm:J), including
computability.

We specify the maximal Hodge cover by **its universal property**
(as highlighted at the start of §J.1), not via root data. We're asking
that it lift the actual Hodge cocharacter and dominate all connected central
covers over ℚ lifting that cocharacter, by a unique morphism of covers.

`Algorithm` asks for the theorem on systems supplied with the
effective data of §A, with geometry expression seeds to be specialized as
for thm:A. We'll also seek `FromPeriod` for the alternative period
input.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Effective

/-! ## The maximal Hodge cover -/

variable {n : Type} [DecidableEq n] [Fintype n]
variable (H : Subgroup (GL n ℂ)) (μ : ℂˣ → GL n ℂ)
variable {m : Type} [DecidableEq m] [Fintype m]
variable {D : Subgroup (GL m ℂ)} (π : D →* GL n ℂ)

/-- Connected central cover over ℚ lifting the Hodge cocharacter.
The source may be any connected ℚ-subgroup of any GL. -/
structure HodgeCover : Prop where
  source : ZClosed (SetLike.coe D)
  source_rat : DefinedOver ℚ (SetLike.coe D)
  connected : ZConnected (SetLike.coe D)
  regular : Regular π
  rational : RationalOn ℚ π
  surjects : π.range = H
  ker_finite : (SetLike.coe π.ker).Finite
  central : ∀ z ∈ π.ker, ∀ y, Commute z y
  lifts : ∃ ν : ℂˣ →* D, Regular ν ∧ ∀ t, π (ν t) = μ t

/-- The initial such cover: the maximal Hodge cover. -/
structure MaxHodgeCover : Prop extends HodgeCover H μ π where
  dominates {k : Type} [DecidableEq k] [Fintype k]
    {D' : Subgroup (GL k ℂ)} (π' : D' →* GL n ℂ) :
    HodgeCover H μ π' →
      ∃ φ : D →* D', Regular φ ∧ RationalOn ℚ (fun y => (φ y).val) ∧
        Function.Surjective φ ∧ (∀ y, π' (φ y) = π y) ∧
        ∀ ψ : D →* D', Regular ψ → (∀ y, π' (ψ y) = π y) → ψ = φ

/-- Hodge maximal means the identity is itself the maximal cover. -/
def HodgeMaximal : Prop :=
  MaxHodgeCover H μ H.subtype

/-! ## The theorem -/

variable {F : IntermediateField ℚ ℂ}

/-- The adelic output.
Equation lists, indices of the covering morphism (projection of
coordinates), exceptional primes bound, congruence depth, and list of
(global cohomology class, finite union of congruences). -/
structure Report (n : Type) [DecidableEq n] [Fintype n] where
  G : Model n
  cover : Cover G
  b : ℕ
  a : ℕ
  rows : List (Row cover)

instance [ERep n] : ERep (Report n) where
  task r := getE r.G ∧ₑ getE r.cover ∧ₑ getE r.b ∧ₑ getE r.a ∧ₑ getE r.rows

/-- Exact adelic image assertions over connected-monodromy field. -/
structure Correct (ρ : GK F →* GL n ZHat) (r : Report n) : Prop where
  target : r.G.pts ℂ = SetLike.coe H
  reduced : r.G.Reduced ∧ r.cover.H.Reduced
  good : r.cover.Good
  max_cover : MaxHodgeCover H μ
    ((r.G.group ℂ).subtype.comp good.iso.toIsHom.hom)
  exact_image : ImageDescription ρ r.cover r.b r.a r.rows
  adelic : AdelicComparison ρ r.cover
  open_iff : AdelicOpen r.G ρ ↔ HodgeMaximal H μ

variable {K : IntermediateField ℚ ℂ} [NumberField K] (X : Sys K n)

/-- Stability promise in the selected basis. We ask it even only after
extension to the connected-monodromy field. -/
def Stable : Prop :=
  ∀ (p : Nat.Primes) (σ : GK X.componentField),
    (X.base X.le_componentField).rhoAdic p σ ∈ Set.range (rationalize p)

/-- The adelic report is correct for the restricted representation. -/
def CorrectFor (r : Report n) : Prop :=
  ∃ ρ : GK X.componentField →* GL n ZHat,
    (∀ p σ, (X.base X.le_componentField).rhoAdic p σ =
      rationalize p (localRep ρ p σ)) ∧
    Correct (X.mt RI.hod) (fun t => X.T (.hod (t, 1))) ρ r

/-- The outputs over both fields. -/
def answer [ERep n] : ETask :=
  componentsTask X ∧ₑ (ALL _ : Stable X, FIND r, CorrectFor X r)

/-- Use the basis whose columns in the given coordinates are `s`. -/
def framed (s : GL n ℚ) : Sys K n :=
  X.changeFrames (GeneralLinearGroup.map (algebraMap ℚ ℂ) s⁻¹) 1

/-- **Adelic image algorithm**, on expression input as in theorem A and
a choice of basis (rational matrix).

* Even without any stability promise, compute the connected-monodromy
  field F and one coset representative per component to any requested
  precision (`componentsTask`).
* If the basis gives a stable lattice (even just over F), give also
  report describing the exact adelic image over F.
-/
def Algorithm (seed : SysData) : Prop :=
  Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K]
    (i : EFI) (e : GeoExpr K i),
    nfData K ⟶ₑ e.input seed ⟶ₑ
    INPUT s : GL i ℚ, ALL (X : Sys K i) (_ : e.Fits X),
      answer (framed X s))

def answerData : SysData := fun _ _ _ _ _ _ X => answer X

/-- With period matrix input (as KZ fractions) already in the desired frame. -/
def FromPeriod (geo : GeoPred) : Prop :=
  SysReduction (sysPeriodData geo) answerData

end OAI.NumberTheory.Transcendence.MumfordTate.J
