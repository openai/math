module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plinth.Germs
public import OAI.NumberTheory.Langlands.LatticeModifications.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.SaleBook.Listen
public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook

/-!
# Slope-inequality service interface

We need pressure inequalities for tight fits for each choice of the
archimedean parameters; in particular, parameters used to select poses
needn't coincide with the root's parameters. Only compactness is needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open MGL Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}

namespace Station
open Crystal

@[ext]
structure ArchFiber (S : FieldSetup F) (I : Type*) where
  label : I → AutoSpace S.n F
  offset : I → Badge → Offset S.n F

variable (r : Station I l y)

namespace ArchFiber
variable (w : ArchFiber S I)

def Valid (U : UFrame I) (A : Badges) : Prop :=
  ∃ n, ∀ᶠ i in U.f, ∀ b ∈ A, (Offset.adel (w.offset i b))⁻¹ • w.label i ∈ S.levels n

def restrict (A : Badges) (k : ℕ)
    (R : ∀ i, Set ((r.v i).quake k).Pair) : Set (Σ i, r.poses A i) :=
  {P | ∃ hk : k ∈ A.slots, P.2.label ⟨k,hk⟩ = w.label P.1 ∧ P.2.offset = w.offset P.1 ∧
    P.2.pair ⟨k,hk⟩ ∈ R P.1}

end ArchFiber

variable [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]


/-- Allowed tests. -/
abbrev Assays := ∀ k, (X : Plinth r.v k) → (X.Regions → ℝ → Prop) → Prop

def FiberTest (U : UFrame I) (A : Badges) (c : Capsule C (r.poses A)) : r.Assays :=
  fun k _ D => A.slots = {k} ∧ ∃ h : c.Valid U, ∃ v T, ∃ w : ArchFiber S I, w.Valid U A ∧
    D = (fun R => (c.book h v).Fits T (w.restrict r A k R))

structure Facets (U : UFrame I) (Test : r.Assays) (k : ℕ) (X : Plinth r.v k)
    (β : I → ℝ) : Prop where
  gate (D) : Test k X D → Gate X.cone (fun z => D (X.tower β z))
  holes (D) : Test k X D → X.NoHoles U β D
  turn {z η} : CanRise X.cone z η →
    ∃ G : X.Grille, G.Rooted U β z ∧ ∀ D, Test k X D →
      ∀ w, (∀ᶠ i in U.f, w i ∈ X.cone) → G.Entails U β z η w D

def Chisel (U : UFrame I) (Test : r.Assays) : Prop :=
  ∀ k (X : Plinth r.v k), X.Good U (r.v0.tariff k) →
    ∀ β, (∀ᶠ i in U.f, 0 < β i) → r.Facets U Test k X β

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
