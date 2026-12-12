module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketLift
public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.CrDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Measure

/-!
# From realizations to discrepancy tests

Spec of first transition of §B, going from a would-be counterexample to
the fixed-vector theorem to one measured system tested by a sharp
discrepancy, at a single prime.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix
open Groups L M Arith.Local

variable {p : Nat.Primes} {T U : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
variable {F : Type} [Fintype F] [DecidableEq F]

def Scope.Accepts (e : Scope p) (t : Sys ⊥ Unit) : Prop :=
  ∀ ι, ((t.pp p ι).val () ()) ^ 2 = e.t ι ^ 2

/-- On Galois-invariant rational vectors, p-adic readings come from a
single vector over ℚ_p. -/
def Scope.Agrees (e : Scope p) (geo : GeoPred) : Prop :=
  AllRat geo fun _ _ _ X => ∀ v, IsRationalPoint ℚ v →
    (∀ σ, (X.rho p σ).val *ᵥ v = v) →
    ∃ c, ∀ ι, (X.pp p ι).val *ᵥ v = e.j ι ∘ c

structure Test.Lit (s : Test p T U) (e : Scope p) (X : Sys ⊥ T)
    (C : Core T F) (ρ : GQ →* GL T ZHat) : Prop where
  arch : s.Arch C.P.val
  pad (ι) : s.Reads (X.pp p ι).val (e.j ι) (e.t ι)
  carries (σ : GQ) : s.Carries ((ρ σ).val.map (ZHat.proj p)) (cycQ p σ).val

def Excludes (e : Scope p) (extra : Append) : Prop :=
  ∀ {T U F : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
    [Fintype F] [DecidableEq F] (s : Test p T U)
    (X : Sys ⊥ T) (C : Core T F) (ρ : GQ →* GL T ZHat),
    Realizes X C ρ → extra p X C ρ → ¬s.Lit e X C ρ

def Preface : Prop :=
  ∀ (geo : GeoPred) (t : Sys ⊥ Unit) (extra : Append) (e : ∀ p, Scope p),
    GeoClosed geo → t.EtTate → Measures geo t extra →
    (∀ p, (e p).Accepts t) → (∀ p, (e p).Agrees geo) →
    (∀ p, Excludes (e p) extra) →
    FixedVectorAll geo

end OAI.NumberTheory.Transcendence.MumfordTate.B
