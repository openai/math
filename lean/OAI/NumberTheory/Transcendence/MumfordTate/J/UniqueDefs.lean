module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.PiOneSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageAlgebra
public import OAI.NumberTheory.Transcendence.Groups.Group.Model

/-! # Intrinsic adelic characterization

A maximal Hodge cover is a connected ℚ-isogeny characterized up
to unique isomorphism by the Hodge criterion. Here specify the
additional adelic characterization and functoriality.

We use the equations-based language for groups and the
functor of points over ℚ (`Groups.Group.Model`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Function
open scoped Adeles

variable {n : Type} [DecidableEq n] [Fintype n]
    {G : Subgroup (GL n ℂ)}
    {n' : Type} [DecidableEq n'] [Fintype n']
    {G' : Subgroup (GL n' ℂ)}
    {m : Type} [DecidableEq m] [Fintype m]
    {H : Subgroup (GL m ℂ)}
    {m' : Type} [DecidableEq m'] [Fintype m']
    {H' : Subgroup (GL m' ℂ)}

def RationalCover.adelicMap {p : H →* G} (h : RationalCover p) :
    h.defined.modelSubgroup AF →* GL n AF :=
  (show Regular (G.subtype.comp p) from
    h.regular.subtype_val).evalModelHom h.rational h.defined AF

def AdelicMatches (Γ : Subgroup (GL n AF)) {p : H →* G} (h : RationalCover p) : Prop :=
  ∃ U : Subgroup (h.defined.modelSubgroup AF),
    IsOpen (SetLike.coe U) ∧ IsCompact (SetLike.coe U) ∧
    Γ.Commensurable (U.map h.adelicMap)

/-- Maximality (this implies it is a RationalCover in applications). -/
def IsMaxCover (p : H →* G) (μ : ℂˣ → GL n ℂ) : Prop :=
  MaxHodgeCover G μ (G.subtype.comp p)

/-- Isomorphism over ℚ and G. -/
structure IsCoverIso (p : H →* G) (p' : H' →* G) (e : H ≃* H') : Prop where
  regular : Regular e
  rational : RationalOn ℚ (fun y => (e y).val)
  regular_symm : Regular e.symm
  rational_symm : RationalOn ℚ (fun y => (e.symm y).val)
  over (y) : p' (e y) = p y

/-- Adelic image in arbitrary basis (no stability promise). -/
structure AdelicCharacterization (G : Subgroup (GL n ℂ)) (μ : ℂˣ → GL n ℂ)
    (Γ : Subgroup (GL n AF)) : Prop where
  exists_cover : ∃ (d : ℕ) (H : Subgroup (GL (Fin d) ℂ)) (p : H →* G),
    RationalCover p ∧ IsMaxCover p μ
  matches_iff
    {m : Type} [DecidableEq m] [Fintype m] {H : Subgroup (GL m ℂ)}
    (p : H →* G) (hp : RationalCover p) :
    AdelicMatches Γ hp ↔ IsMaxCover p μ
  unique
    {m : Type} [DecidableEq m] [Fintype m] {H : Subgroup (GL m ℂ)}
    {m' : Type} [DecidableEq m'] [Fintype m'] {H' : Subgroup (GL m' ℂ)}
    (p : H →* G) (p' : H' →* G) :
    IsMaxCover p μ → IsMaxCover p' μ → ∃! e, IsCoverIso p p' e
  open_iff :
    IsOpen {x : modelPoints ℚ G AF | x.val ∈ Γ} ↔ HodgeMaximal G μ

variable {K : IntermediateField ℚ ℂ} [NumberField K] (X : Sys K n)

/-- The image over the connected monodromy field is open. -/
def IntrinsicOpen : Prop :=
  IsOpen {x : modelPoints ℚ (X.mt RI.hod) AF |
    ∃ σ : GK X.componentField, ∀ p : Nat.Primes,
      GeneralLinearGroup.map (afEval p).toRingHom x.val =
        (X.base X.le_componentField).rhoAdic p σ}

/-- Characterization by the image of the adelic representation. -/
def Intrinsic : Prop :=
  (IntrinsicOpen X ↔ HodgeMaximal (X.mt RI.hod) (fun t => X.T (.hod (t,1)))) ∧
  ∃ ρ : GK X.componentField →* GL n AF, Continuous ρ ∧
    (∀ σ, ρ σ ∈ modelPoints ℚ (X.mt RI.hod) AF) ∧
    (∀ σ (p : Nat.Primes), GeneralLinearGroup.map (afEval p).toRingHom (ρ σ) =
      (X.base X.le_componentField).rhoAdic p σ) ∧
    AdelicCharacterization (X.mt RI.hod) (fun t => X.T (.hod (t,1))) ρ.range

def IntrinsicAll (geo : GeoPred) : Prop :=
  AllSys geo (fun _ _ _ _ _ X => Intrinsic X)

/-- Surjection over ℚ compatible with the Deligne cocharacters. -/
structure CompatibleSurjection
    (μ : ℂˣ → GL n ℂ) (μ' : ℂˣ → GL n' ℂ) (f : G →* G') : Prop where
  regular : Regular f
  rational : RationalOn ℚ (fun y => (f y).val)
  surjective : Surjective f
  compatible (t) : ∃ g : G, g.val = μ t ∧ (f g).val = μ' t

structure SurjectionLift (f : G →* G') (p : H →* G) (p' : H' →* G') : Prop where
  lift : ∃ L : H →* H', Regular L ∧ RationalOn ℚ (fun y => (L y).val) ∧
    (∀ h, p' (L h) = f (p h)) ∧ Surjective L ∧ ZConnected (SetLike.coe L.ker) ∧
    (∀ L' : H →* H', Regular L' → (∀ h, p' (L' h) = f (p h)) → L' = L)

/-- Functoriality of maximal Hodge covers under compatible surjections.
This applies in particular to restriction to tensor subcategories. -/
def Functorial : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {G : Subgroup (GL n ℂ)}
    {n' : Type} [DecidableEq n'] [Fintype n'] {G' : Subgroup (GL n' ℂ)}
    {m : Type} [DecidableEq m] [Fintype m] {H : Subgroup (GL m ℂ)}
    {m' : Type} [DecidableEq m'] [Fintype m'] {H' : Subgroup (GL m' ℂ)}
    {μ : ℂˣ → GL n ℂ} {μ' : ℂˣ → GL n' ℂ} (f : G →* G')
    (p : H →* G) (p' : H' →* G'),
    CompatibleSurjection μ μ' f → IsMaxCover p μ → IsMaxCover p' μ' →
      SurjectionLift f p p'

end OAI.NumberTheory.Transcendence.MumfordTate.J
