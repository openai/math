module

public import OAI.NumberTheory.Langlands.Grading.Grade
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Group.Conj

/-!
# Unramified vertical incidence scenes

Finite layout interface replacing P7 constituents §Q-diagrams.
Low and high sides are grouped immediately by labels; the fine radial meshes, upper
jets, etc. are not visible. A side is requested at any `g`, and its vertex labels
are `g * t i` with `t` a small right perturbation, the perturbation list common to
all sides. Grading vertically gives matching of sides shifted by Frobenius at a fixed
test place.

Bindings for ordinary arithmetic Frobenius are supplied separately. `Strips` is
an additional refinement used to test several Frobenius elements in the same scene.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

/-- Input for scenes for a tower and a list of unramified Frobenius tests.
`G` is typically an absolute Galois group, `V` all finite places, `logQ` log-residue
field size. Edges have witnesses (Frobenius elements at degree-one places) modulo
`congr` to word precision `n`. Missing edges for any sample `S` are charged to
`missing S y c`, usually the omitted mass of degree-one places in a log-window.
-/
structure Board (G V : Type) where
  congr : ℕ → G → G → Prop
  logQ : V → ℝ
  frob : V → G
  degreeOne : Set V
  missing : Set V → ℝ → ℝ → ℝ
  tests : Set V

/-- Error budget. Lengths are in normalized units, with total mass 1. -/
def err (n : ℕ) : ℝ :=
  Real.exp (-(Real.log n ^ 2))

def early (n : ℕ) : ℝ := Real.log n ^ 8

/-- Range of permitted log-radii for high requests. -/
def window (n : ℕ) : Set ℝ := Set.Icc (early n) n

variable {G V : Type} [Group G]

/-- A witness in `S` for interaction of two vertex labels `g` (low), `h` (high at y). -/
def Board.Linked (b : Board G V) (c : ℝ) (n : ℕ) (S : Set V) (y : ℝ) (g h : G) : Prop :=
  ∃ v ∈ S, v ∈ b.degreeOne ∧ |b.logQ v - y| ≤ c ∧
    ∃ σ, IsConj (b.frob v) σ ∧ b.congr n (h * g⁻¹) σ

variable {C : Ac} [Abel C]

/-- Incidence scene. `k` coarse depth, `c` fixed constant, `n` fine depth.

`low g` has vertices indexed by `I` with labels `g * t i`, and similarly
`high v y h`. There is an approximate common refinement by vertex pairs;
no specific masses required besides the bound for bad pairs. All `high` layouts
are exact splits; interaction of different sides may still have error.
-/
structure Scene (b : Board G V) (k : ℕ) (c : ℝ) (n : ℕ) (ℓ : Length C ℝ) (X : C) where
  length : ℓ X = 1
  I : Type
  [fin : Fintype I]
  t : I → G
  coarse (i) : b.congr k (t i) 1
  low : G → Layout X I
  high : V → ℝ → G → Split X I
  low_defect (g) : (low g).defect ℓ ≤ err n
  edge {v y} (hv : v ∈ b.tests) (hy : y ∈ window n) (g h : G) :
    ∃ L : Layout X (I × I),
      L.defect ℓ ≤ err n ∧
      L.Refines ℓ (low g) Prod.fst (err n) ∧
      L.Refines ℓ (high v y h).layout Prod.snd (err n) ∧
      ∀ S, ℓ.sb (L.split.part {i | ¬ b.Linked c n S y (g * t i.1) (h * t i.2)})
        ≤ err n + c * b.missing S y c

attribute [instance] Scene.fin

variable {b : Board G V} {k : ℕ} {c : ℝ} {n : ℕ} {ℓ : Length C ℝ} {X : C}

/-- Grading, copying each high request at `v` onto the split `view`. -/
structure Lift (s : Scene b k c n ℓ X) (v : V) where
  height : ℕ
  grade : Grading X X (Fin height)
  view : ℝ → G → Split X s.I
  copies {y} (hy : y ∈ window n) (g : G) :
    grade.Copies ℓ (s.high v y g).layout (view y g).layout (err n)

/-- For the basic (single-prime) shifts, moving the request from `(y,g)` to
`(y+j log q, ψ^j * g)` gives, after grading, the same split up to small error. -/
def Lift.Match {s : Scene b k c n ℓ X} {v : V} (L : Lift s v) (ψ : G) : Prop :=
  ∀ (j : ℕ) {y : ℝ}, y ∈ window n → y + j * b.logQ v ∈ window n → ∀ g,
    (L.view y g).layout.Aligns ℓ (L.view (y + j * b.logQ v) (ψ ^ j * g)).layout (err n)

def Scene.Single (s : Scene b k c n ℓ X) : Prop :=
  ∀ v ∈ b.tests, ∀ ψ, IsConj (b.frob v) ψ → ∃ L : Lift s v, L.Match ψ

def chunk (n : ℕ) : ℕ := ⌊Real.log n⌋₊

/-- A lift with two scales:
* near log-radius `early n`, a shift, conjugate to a chosen one separately on each
  piece and agreeing to `chunk n` digits;
* at far log-radius `10 * early n`, no shift, but direct alignment with the
  original high layout.

Conceptually, `place` splits according to prolongations of `v`. At the graded
stage all views are jointly split with `place`. -/
structure Strips (s : Scene b k c n ℓ X) (v : V) (ψ : G) extends Lift s v where
  J : Type
  [fin : Fintype J]
  place : Split X J
  σ : J → G
  conj (i) : IsConj ψ (σ i)
  approx (i) : b.congr (chunk n) (σ i) ψ
  both : ℝ → G → Split X (J × s.I)
  fst {y} (hy : y ∈ window n) (g : G) : (both y g).map Prod.fst = place
  snd {y} (hy : y ∈ window n) (g : G) : (both y g).map Prod.snd = view y g
  shift (g : G) :
    ∃ f : J → s.I → s.I,
      (∀ i j, b.congr n (ψ * g * s.t (f i j)) (σ i * (g * s.t j))) ∧
      (both (early n) g).layout.Refines ℓ
        (both (early n + b.logQ v) (ψ * g)).layout (fun p => (p.1, f p.1 p.2)) (err n)
  anchor (g : G) :
    (view (10 * early n) g).layout.Aligns ℓ (s.high v (10 * early n) g).layout (err n)

attribute [instance] Strips.fin

def Scene.Multi (s : Scene b k c n ℓ X) : Prop :=
  ∀ v ∈ b.tests, ∀ ψ, IsConj (b.frob v) ψ → Nonempty (Strips s v ψ)

end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
