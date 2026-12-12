module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.GlobalSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.SpreadDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.J.DepthBasic
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.GroupTheory.Commensurable

/-! # Exact adelic image: formulas

For the outputs of the algorithm of theorem J in paper 1.
We work in coordinates of the given stable lattice.

* A row consists of a representative of a global cohomology class,
  plus congruences at the exceptional primes.
* Boundaries and localizations are expressed by actual cocycle representatives.
* `ImageDescription`: correctness conditions including (J-image).
* We also set up adele topology and commensurability language.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix Effective Arith.Local

variable {n : Type} [DecidableEq n] [Fintype n]
variable {G : Model n}

structure Row (c : Cover G) where
  /-- Gives cocycle `alpha B`. -/
  B : GL (Fin c.m) qbar
  /-- Congruences: satisfy if jointly congruent to one center from the list. -/
  centers : List (Matrix n n ℕ)

instance [ERep n] (c : Cover G) : ERep (Row c) :=
  .via fun w => (w.B, w.centers)

abbrev IntTuples (n : Type) [DecidableEq n] [Fintype n] :=
  (p : Nat.Primes) → GL n ℤ_[p]

abbrev Bad (b : ℕ) := {p : Nat.Primes // p.val ≤ b}

abbrev BadTuples (n : Type) [DecidableEq n] [Fintype n] (b : ℕ) :=
  (p : Bad b) → GL n ℤ_[p.1]

def rationalize (p : Nat.Primes) : GL n ℤ_[p] →* GL n ℚ_[p] :=
  GeneralLinearGroup.map PadicInt.Coe.ringHom

variable {c : Cover G}

abbrev Embeddings := (p : Nat.Primes) → qbar →+* Qpbar p

namespace Row

variable (w : Row c) (b a : ℕ)

/-- Compact open specification at the finite set of exceptional primes:
matrices with integral entries (and integral inverse) satisfying one of
the listed congruences, jointly on this finite set. -/
def C : Set (BadTuples n b) :=
  {x | (∀ p, x p ∈ G.pts ℤ_[p.1]) ∧ ∃ z ∈ w.centers, ∀ p : Bad b,
    (redPow p.1 a (x p)).val = z.map Nat.cast}

def RationalC : Set ((p : Bad b) → G.pts ℚ_[p.1]) :=
  {y | ∃ x ∈ w.C b a, ∀ p, (y p).val = rationalize p.1 (x p)}

def loc {p : Nat.Primes} (ι : qbar →+* Qpbar p) :
    GQp p → GL (Fin c.m) (Qpbar p) :=
  locCochain ι (alpha w.B)

/-- Boundary class contains the localized cocycle. -/
def localFiber {p : Nat.Primes} (ι : qbar →+* Qpbar p) :
    Set (GL n ℤ_[p]) :=
  {x | x ∈ G.pts ℤ_[p] ∧ w.loc ι ∈ c.boundary p x}

/-- Piece of the disjoint union. -/
def piece (ι : Embeddings) : Set (IntTuples n) :=
  {x | (fun (p : Bad b) => x p.1) ∈ w.C b a ∧
    ∀ p : Nat.Primes, b < p.val → x p ∈ w.localFiber (ι p)}

def Distinguishable (w' : Row c) : Prop :=
  ∃ p : Nat.Primes, b < p.val ∧
    ∀ (ι : qbar →+* Qpbar p), ¬ ∃ z ∈ c.Z (Qpbar p), ∀ g,
        w'.loc ι g = z⁻¹ * w.loc ι g * GeneralLinearGroup.map g.toRingHom z

structure Valid : Prop where
  color : c.ValidColor w.B
  unramified (p : Nat.Primes) (hp : b < p.val) (ι : qbar →+* Qpbar p)
    (g : GQp p) (hg : g ∈ inertia p) :
    w.loc ι g = 1
  residual_rule (p : Nat.Primes) (hp : b < p.val)
    (ι : qbar →+* Qpbar p) (x : GL n ℤ_[p]) (hx : x ∈ G.pts ℤ_[p]) :
    x ∈ w.localFiber ι ↔
      reduceGL p ∘ w.loc ι ∈ c.residualBoundary p x
  open_C : IsOpen (w.RationalC b a)
  compact_C : IsCompact (w.RationalC b a)
  nonempty (ι : Embeddings) : (w.piece b a ι).Nonempty

end Row

def Cover.BoundarySurjective (c : Cover G) (p : Nat.Primes) : Prop :=
  ∀ a : GQp p → GL (Fin c.m) (Qpbar p),
    Continuous a → (∀ g, a g ∈ c.Z (Qpbar p)) →
    (∀ g ∈ inertia p, a g = 1) →
    (∀ g h, a (g * h) = a g * GeneralLinearGroup.map g.toRingHom (a h)) →
    ∃ x ∈ G.pts ℤ_[p], a ∈ c.boundary p x

variable {K : IntermediateField ℚ ℂ}

def jointRep (ρ : GK K →* GL n ZHat) : GK K →* IntTuples n where
  toFun σ p := localRep ρ p σ
  map_one' := funext fun p => map_one (localRep ρ p)
  map_mul' _ _ := funext fun p => map_mul (localRep ρ p) _ _

structure ImageDescription (ρ : GK K →* GL n ZHat) (c : Cover G)
    (b a : ℕ) (l : List (Row c)) : Prop where
  spread : c.Spread b
  mod_good (p : Nat.Primes) (hp : b < p.val) : c.ModGood p
  boundary_surjective (p : Nat.Primes) (hp : b < p.val) : c.BoundarySurjective p
  rep : IsRep G ρ
  inertia (p : Nat.Primes) (hp : b < p.val) : GeneratedAt c ρ p
  product (x : IntTuples n) :
    (∀ p : Nat.Primes, b < p.val → x p ∈ c.star ℤ_[p]) →
    (∀ p : Nat.Primes, p.val ≤ b → x p = 1) →
    x ∈ Set.range (jointRep ρ)
  rows : ∀ w ∈ l, w.Valid b a
  distinct_localizations : l.Pairwise (fun w w' => w.Distinguishable b w')
  disjoint (ι : Embeddings) :
    l.Pairwise (fun w w' => Disjoint (w.piece b a ι) (w'.piece b a ι))
  formula (ι : Embeddings) :
    Set.range (jointRep ρ) = ⋃ w ∈ l, w.piece b a ι

/-! ## Adelic topology -/

open scoped RestrictedProduct

/-- Finite adeles of ℚ. -/
abbrev AF := Πʳ p : Nat.Primes, [ℚ_[p], PadicInt.subring p]

def afMap : ZHat →+* AF where
  toFun := RestrictedProduct.structureMap _ _ _
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def adelicRep (ρ : GK K →* GL n ZHat) : GK K →* GL n AF :=
  (GeneralLinearGroup.map afMap).comp ρ

def AdelicOpen (G : Model n) (ρ : GK K →* GL n ZHat) : Prop :=
  IsOpen { x : G.pts AF | x.val ∈ Set.range (adelicRep ρ) }

structure AdelicComparison (ρ : GK K →* GL n ZHat) (c : Cover G) : Prop where
  hom : c.IsHom AF
  continuous : Continuous (adelicRep ρ)
  mem (σ) : adelicRep ρ σ ∈ G.pts AF
  commensurable : ∃ U : Subgroup (c.H.group AF),
    IsOpen (SetLike.coe U) ∧ IsCompact (SetLike.coe U) ∧
    (adelicRep ρ).range.Commensurable
      (U.map ((G.group AF).subtype.comp hom.hom))

end OAI.NumberTheory.Transcendence.MumfordTate.J
