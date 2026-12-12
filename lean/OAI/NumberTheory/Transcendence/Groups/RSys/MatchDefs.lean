module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs

/-!
# Matched presentations

To formulate and prove absolute Hodge statements (compatibility in
the different realizations **including change of complex embedding**),
we set up a language to track conjugate systems together.

Fix an automorphism `σ` of ℂ; one system `X` and its would-be conjugate
`Y` are presented in *matched de Rham frames*. There are also (optionally)
other transports, given as Betti matrices `c e`, `e : E`. For instance,
for each prime one has a transport of étale realizations under conjugacy,
given by such a matrix (using Betti comparison and embedding scalars).

`Matches σ B X Y c` allows starting with any class `B` of recognized matches,
then closing under (corresponding) subobjects and quotients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix
open Function (Injective Surjective)

variable {K L : IntermediateField ℚ ℂ} {I J E : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Predicates on pairs of systems with optional transport data. -/
abbrev MatchPred (K : IntermediateField ℚ ℂ) (I : Type*)
    (L : IntermediateField ℚ ℂ) (J E : Type*) :=
  ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a],
    RSys K I a → RSys L J a → (E → GL a ℂ) → Prop

/-- Matched morphisms between pairs: one on each side, matched in the
de Rham frames under `σ`, also compatible with the transports indexed by `E`. -/
structure MatchedHom (σ : GalC)
    (X : RSys K I n) (Y : RSys L J n) (c : E → GL n ℂ)
    (X' : RSys K I m) (Y' : RSys L J m) (c' : E → GL m ℂ)
    (f g : Matrix m n ℂ) : Prop where
  fst : X.IsHom X' f
  snd : Y.IsHom Y' g
  dR : twist σ (X.dR X' f) = Y.dR Y' g
  comm (e : E) : (c' e).val * f = g * (c e).val

/-- Matched presentations: from a base class by corresponding subobjects
and quotients. -/
inductive Matches (σ : GalC) (B : MatchPred K I L J E) : MatchPred K I L J E
  | of ⦃a : Type⦄ [DecidableEq a] [Fintype a]
      ⦃X : RSys K I a⦄ ⦃Y : RSys L J a⦄ ⦃c : E → GL a ℂ⦄ :
      B X Y c → Matches σ B X Y c
  | mono ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃X : RSys K I a⦄ ⦃Y : RSys L J a⦄ ⦃c : E → GL a ℂ⦄
      ⦃X' : RSys K I b⦄ ⦃Y' : RSys L J b⦄ ⦃c' : E → GL b ℂ⦄
      ⦃f g : Matrix b a ℂ⦄ :
      Matches σ B X' Y' c' →
      MatchedHom σ X Y c X' Y' c' f g →
      Injective f.mulVec → Injective g.mulVec →
      Matches σ B X Y c
  | epi ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃X : RSys K I a⦄ ⦃Y : RSys L J a⦄ ⦃c : E → GL a ℂ⦄
      ⦃X' : RSys K I b⦄ ⦃Y' : RSys L J b⦄ ⦃c' : E → GL b ℂ⦄
      ⦃f g : Matrix b a ℂ⦄ :
      Matches σ B X Y c →
      MatchedHom σ X Y c X' Y' c' f g →
      Surjective f.mulVec → Surjective g.mulVec →
      Matches σ B X' Y' c'

/-- Closure of a class of pairs under tensor operations. -/
structure MatchPred.TensorClosed (B : MatchPred K I L J E) : Prop where
  unit : B (unit K I) (unit L J) 1
  sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃X : RSys K I a⦄ ⦃Y : RSys L J a⦄ ⦃c : E → GL a ℂ⦄
    ⦃X' : RSys K I b⦄ ⦃Y' : RSys L J b⦄ ⦃c' : E → GL b ℂ⦄ :
    B X Y c → B X' Y' c' →
    B (X.sum X') (Y.sum Y') (fun e => glSum (c e, c' e))
  tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃X : RSys K I a⦄ ⦃Y : RSys L J a⦄ ⦃c : E → GL a ℂ⦄
    ⦃X' : RSys K I b⦄ ⦃Y' : RSys L J b⦄ ⦃c' : E → GL b ℂ⦄ :
    B X Y c → B X' Y' c' →
    B (X.tens X') (Y.tens Y') (fun e => glTens (c e, c' e))
  dual ⦃a : Type⦄ [DecidableEq a] [Fintype a]
    ⦃X : RSys K I a⦄ ⦃Y : RSys L J a⦄ ⦃c : E → GL a ℂ⦄ :
    B X Y c →
    B X.dual Y.dual (fun e => glDual (c e))

/-- Comparison jump from X to would-be conjugate Y. -/
def bridge (X : RSys K I n) (Y : RSys L J n) (σ : GalC) : GL n ℂ :=
  Y.P⁻¹ * twist σ X.P

lemma bridge_self (X : RSys K I n) (σ : GalC) :
    X.bridge X σ = X.jump σ := rfl

/-- The transport property. Here `M` and `N` will be groups defined over ℚ:
the Mumford–Tate groups of X and Y. Says

* the coset through the bridge is a bitorsor under M on the right and N on the left,
* it is defined over ℚ (all twists of this point are in the coset),
* the given transports are in this bitorsor.

Consequently this bitorsor transports rational Hodge vectors to
well defined rational Hodge vectors, likewise for Hodge substructures. -/
structure Transport (σ : GalC) (X : RSys K I n) (Y : RSys L J n)
    (c : E → GL n ℂ) (M N : Subgroup (GL n ℂ)) : Prop where
  conj (g : GL n ℂ) : X.bridge Y σ * g * (X.bridge Y σ)⁻¹ ∈ N ↔ g ∈ M
  twists (τ : GalC) : (X.bridge Y σ)⁻¹ * twist τ (X.bridge Y σ) ∈ M
  coset (e : E) : (X.bridge Y σ)⁻¹ * c e ∈ M

end OAI.NumberTheory.Transcendence.Groups.RSys
