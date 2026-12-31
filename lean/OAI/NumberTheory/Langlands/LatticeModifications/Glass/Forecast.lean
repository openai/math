module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Stall

/-!
# Expectations used to start a sharp run
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open Crystal
namespace Role

variable (X : Role U r) (b : Audio f C P v)

def loop (t : X.d.Tape X.A) : Role U r := { X with t }

structure Mint (N : Stand r.v Z) : Prop extends X.Ready b N where
  mono {s t : Tint} (g : s ≤ t) {z} (hz : z ∈ wing N.cone) (h) :
    X.board b N t z h ≤ X.board b N s z h
  scale (s : Tint) {z} (hz : z ∈ wing N.cone) (h) :
    rk (X.board b N s z h) = X.factor s * rk (X.board b N 0 z h)

def Coarse (N : Stand r.v Z) : Prop :=
  ∀ z ∈ N.cone, ∃ K, GoodCone K ∧ K ⊆ N.cone ∧ (∀ x ∈ K, x + 1 ∈ K) ∧ z ∈ K ∧
    ∃ c ≥ 0, ∀ t,
    SoftCap (wing K) ((X.loop t).board b N 0) c

end Role

structure Forecast (r : Station I l y) (b : Audio f C P v) : Prop where
  mint {Z : Finset ℕ} {X : Role U r} {N : Stand r.v Z} :
    X.Stall N → X.Mint b N
  coarse {k} {X : Role U r} {N : Stand r.v {k}} :
    X.Stall N → X.d.Valid r U X.A → X.Coarse b N
  empty {X : Role U r} {N : Stand r.v ∅} :
    X.Stall N → X.Opened b N ∧ ∀ z h, rk (X.board b N 0 z h) = max h 0

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
