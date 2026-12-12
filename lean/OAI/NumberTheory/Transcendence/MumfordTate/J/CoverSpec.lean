module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Cochar
public import OAI.NumberTheory.Transcendence.Eff.MatrixDefs
public import OAI.NumberTheory.Transcendence.Eff.RealDefs
public import OAI.NumberTheory.Transcendence.Arith.Galois
public import OAI.NumberTheory.Transcendence.Groups.Group.Regular

/-!
# Maximal cover: API

§J.1 of the Mumford–Tate paper. The input: a connected algebraic group `G` over
ℚ, and a cocharacter μ over the algebraic numbers whose conjugates generate
`G` (Galois conjugates, and also conjugation internal to the group). The
output: a connected covering isogeny of `G` over ℚ through which μ lifts,
maximal among such.

* `Cover.IsMaximal`: by the **universal property**; we ask for maximality
  even among covering isogenies over ℂ lifting all Galois conjugates.
* `MaximalCoverAlgorithm`: find such a cover and a lift of the cocharacter.
* `MaximalCoverTheory`: existence and an incidence lemma used in residual
  generation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix Effective

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Value notation incorporating a Galois conjugation and evaluation over ℂ. -/
abbrev Cochar.gal (μ : Cochar n qbar) (σ : GQ) : ℂˣ →* GL n ℂ :=
  ((μ.map σ.toRingHom).base ℂ).hom

/-- Values of all conjugates of the cocharacter. -/
def conjugates (G : Model n) (μ : Cochar n qbar) : Set (GL n ℂ) :=
  {x | ∃ (σ : GQ), ∃ g ∈ G.pts ℂ, ∃ t, x = g * μ.gal σ t * g⁻¹}

structure Generating (G : Model n) (μ : Cochar n qbar) : Prop extends G.Good where
  mem (t : ℂˣ) : (μ.base ℂ).hom t ∈ G.pts ℂ
  generate : G.group ℂ = Subgroup.closure (conjugates G μ)

variable {G : Model n}

namespace Cover

structure IsLift (c : Cover G) (μ : Cochar n qbar) (μ' : Cochar (Fin c.m) qbar) : Prop where
  mem (t : ℂˣ) : (μ'.base ℂ).hom t ∈ c.H.pts ℂ
  q_eq (t : ℂˣ) : c.q ((μ'.base ℂ).hom t) = (μ.base ℂ).hom t

/--
A connected algebraic group over ℚ covering `G` and lifting μ, maximal
in the sense of a geometric universal property.
-/
structure IsMaximal (c : Cover G) (μ : Cochar n qbar) : Prop extends c.Good where
  lifts : ∃ μ', c.IsLift μ μ'
  universal
      {X : Type} [Group X] [Preaffine X] [RegularMul X] [RegularInv X] [Affine X]
      (hx : ZConnected (Set.univ : Set X))
      (p : X →* G.group ℂ) (hp : Regular p) (hs : Function.Surjective p)
      (hf : (p.ker : Set X).Finite)
      (hlift : ∀ σ, ∃ f : ℂˣ →* X, Regular f ∧ ∀ t, (p (f t)).val = μ.gal σ t) :
    ∃! q : c.H.group ℂ →* X, Regular q ∧ ∀ y, (p (q y)).val = c.q y.val

end Cover

/-- Uniform algorithm computing a maximal cover. -/
class MaximalCoverAlgorithm : Prop where
  can : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT (G : Model n) (μ : Cochar n qbar), ALL (_ : Generating G μ),
      SOME c : Cover G, getE c ∧ₑ FIND μ', c.IsMaximal μ ∧ c.IsLift μ μ' ∧ c.H.Reduced)

/-- Concatenate copies of a word. -/
def wordPow {X Y : Type} [Monoid Y] (f : X → Y) (N : ℕ) (x : Fin N → X) : Y :=
  (List.ofFn (fun i => f (x i))).prod

/-- Self-fiber-product on a given subset of the source. -/
def selfIncidence {X Y : Type} (f : X → Y) (U : Set X) : Set (X × X) :=
  {x | x.1 ∈ U ∧ x.2 ∈ U ∧ f x.1 = f x.2}

class MaximalCoverTheory : Prop where
  exists_maximal
      {n : Type} [DecidableEq n] [Fintype n]
      {G : Model n} {μ : Cochar n qbar} (h : Generating G μ) :
    ∃ c : Cover G, c.IsMaximal μ ∧ c.H.Reduced
  /--
  Suppose a regular image generates the cover, and sees all the required
  cocharacters downstairs in a pointed fashion. Then some positive
  convolution power is surjective, with irreducible self-incidence of the
  expected dimension after shrinking to a nonempty open of the source.
  -/
  incidence
      {n : Type} [DecidableEq n] [Fintype n]
      {G : Model n} {μ : Cochar n qbar} {c : Cover G} (hc : c.IsMaximal μ)
      {j b : Type} [Fintype j] [Fintype b]
      (f : (j → b → ℂˣ) → GL (Fin c.m) ℂ)
      (hf : Regular f) (h1 : f 1 = 1)
      (hg : zSubgroupClosure (Set.range f) = c.H.group ℂ)
      (hlift : ∀ σ, ∃ g ∈ G.pts ℂ, ∃ p, Regular p ∧ p 1 = 1 ∧
        ∀ t, c.q (f (p t)) = g * μ.gal σ t * g⁻¹) :
    ∃ N > 0, ∃ U, ZOpen U ∧ U.Nonempty ∧
      Set.range (wordPow f N) = c.H.pts ℂ ∧
      ZIrreducible (selfIncidence (wordPow f N) U) ∧
      zdim (selfIncidence (wordPow f N) U) + zdim (c.H.pts ℂ) =
        2 * N * Fintype.card j * Fintype.card b

end OAI.NumberTheory.Transcendence.MumfordTate.J
