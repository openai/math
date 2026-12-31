module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Opening.Matinee
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Counts
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.GoldMint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Certificate

/-!
# Rent law

Award appointments at finite mint weights and gappy ties.
For calibration with light, an empty-invoice appointment instead
at a chip with focus geometry, and a certificated script.
Here the claims are packaged to use:

* one head and budget for both families across all masks;
* one placement (thus one scene and one pair of rigs)
  accepting the request and billing at the tenant wage;
* this same placement works for every valid layout kit.

This is before any use of roles. Even if a user needs
just a single request, it is important that e.g. the
budget does not depend on a mint decomposition.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

open CategoryTheory.Langlands ArithmeticShtukas
open Lander Author Mandate BoxOffice
open scoped Ac
open Mountain Clearance

section
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V}
  {b : Album x U}
  [Serre.Available.{0}]
  [HaveLocale]

structure Runs (a : Persona b y) (B : Board) (D : Domain S.clock) (o : Thermo a.twin)
    (r : b.run.years.Streets) (X : a.Tenant false r) (Y : a.Tenant true r)
    (H : Head a.site) (cost : Peak.Budget) : Prop where
  enough : H.Enough B.c B.g.min
  award {Ω : Worth.Mask S} {u v : l.Weight} {δ : ℝ} :
    0 < Worth.mass Ω Ω → l.Mint u → l.Mint v → 0 ≤ δ → l.Gap u v Ω δ →
    ∃ (x y : H.D.Rig) (K : Billboard H (a.layout o) Ω x y)
      (px : H.Invoice false x) (py : H.Invoice true y),
      (a.present K px py).Accepted B D.μ cost δ ∧
      (∀ k : Kit, k.Fits → a.Counts H false x (rentalLayout r k) px (X k u)) ∧
      (∀ k : Kit, k.Fits → a.Counts H true y (rentalLayout r k) py (Y k v))
  light {Ω : Worth.Mask S} {A U} (t : l.Till U) :
    0 < Worth.mass Ω Ω → IsCompact (closure A) → Gold.Clear l A Ω → U ⊆ A →
    ∃ (x y : H.D.Rig) (K : Billboard H (a.layout o) Ω x y)
      (px : H.Invoice false x) (py : H.Invoice true y) (s : (H.counter false x).desk.Script),
      (a.present K px py).Accepted B D.μ cost 0 ∧
      Glow.Certificate H (a.layout o) Ω x s ∧
      (∀ k : Kit, k.Fits → a.CountsSlip H false x (rentalLayout r k) s (X k (l.chip U t)))
end

open Wall AG AG.Space

class LeaseLaw : Prop where
  lets
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {V : Vox R p C} {x : Tape P V}
    {b : Album x U}
    [Serre.Available.{0}]
    [LocalCore C] [SemTensor C] [TailTensor C]
    [HaveLocale]
    [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
    [MarkActionLaws p l.ground.k S.n S.Emb] [WTProgram (l.roster Unit)]
    [Orientation l.ground.k] [ChainOrientation p l.ground.k S.n S.Emb]
    [TileOrientation p l.ground.k S.n S.Emb]
    {a : Persona b y} {B : Board} {D : Domain S.clock} {o : Thermo a.twin}
    {r : b.run.years.Streets} {X : a.Tenant false r} {Y : a.Tenant true r} :
    a.Opening B → a.Weathered D o → a.Tenancy B r X Y →
    ∃ H cost, a.Runs B D o r X Y H cost

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
