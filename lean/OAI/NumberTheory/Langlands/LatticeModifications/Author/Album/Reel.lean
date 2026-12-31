module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Hum.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Shoot
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Lease

/-!
# Ribbon growing at each frame
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album

open Lander Supply _root_.Filter Custodian _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Denouement
open scoped Ac

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {b : Album x U} {a : b.Snap} {p₀ : a.Photo} {j : ℕ → ℕ}
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {k : TFun N K}
  [Serre.Available.{0}] {c : Seal.Mode}

omit [Serre.Available] in
lemma lease_song (h : b.run.years.Hum k) (lease : P.Lease k) :
    h.cart.Sings b.run.wide :=
  fun i => ⟨(k.seq (b.run.years i).wires).monoidal, lease _ _ (b.lit i)⟩

variable [ClimaxLaw N] [CurtainLaw N]

theorem Snap.Photo.Page.ribbon (page : p₀.Page j)
    (h : b.run.years.Hum k) (lease : P.Lease k)
    {q} (fq : (p₀.bounty c).Fresco q) :
    q ∈ (h.rail U c p₀.g a.m).ribbon := by
  intro e pat
  exact page.admit (lease_song h lease) (Theme.Show.pat_fair pat) fq

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album
