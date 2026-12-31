module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.RankHom
public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Mobile score expressions

In P7, a score built by a fixed finite number of sums, and changes
of coordinates which are themselves expressed patchwise, is
still testable by rank motion. We record here a grammar for these
expressions. See the `PairMobility` theorem for their behavior.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

open scoped Ac

/-- An ambient for rank tests with specified shift transformations. -/
structure Action (L G : Type) [Lattice L] [BoundedOrder L] [Ranked L]
    {D : Ac.{0}} [Abel D] [Measured D] (X : D) where
  amp : RankHom L (Sb X)
  shift : G → IsoA X X
  stable : ∀ h x, (shift h).hom.push (amp x) = amp x

variable {L I G : Type} [Lattice L] [BoundedOrder L] [Ranked L] [Fintype I] [Add G]
variable {D : Ac.{0}} [Abel D] [Measured D]
variable {X : D}

/-- A patchwise generated cut up to error; `c` bounds the row
Lipschitz cost, `c*|η|` bounds the absolute rank-metric error. -/
def Generated (A : Action L G X) (v : I → L) (η : ℝ) (c : ℝ)
    (f : (I → G) → Sb X) : Prop :=
  ∃ row : I → G → L → Sb X,
    (∀ i g x, row i g x ≤ A.amp x) ∧
    (∀ i g x y, row i g (x ⊔ y) = row i g x ⊔ row i g y) ∧
    (∀ i g x y, gap (row i g x) (row i g y) ≤ c * gap x y) ∧
    (∀ h i g x, (A.shift h).hom.push (row i g x) = row i (g + h) x) ∧
    ∀ s, dist (f s) (Finset.univ.sup (fun i => row i (s i) (v i))) ≤ c * |η|

/-- Generatable, or identically top (since patches need not cover exhaustively),
or identically bottom. -/
def Readable (A : Action L G X) (v : I → L) (η : ℝ)
    (f : (I → G) → Sb X) : Prop :=
  (∀ s, f s = ⊤) ∨ (∀ s, f s = ⊥) ∨ Generated A v η 1 f

/-- A change of coordinates given patchwise on an exact cover. -/
def Route (A : Action L G X) (v : I → L)
    (e : (I → G) → IsoA X X) : Prop :=
  ∃ (S : Finset I) (r : I → G → Mor X X),
    S.sup (fun i => A.amp (v i)) = ⊤ ∧
    (∀ i ∈ S, ∀ g x, (r i g).push (A.amp x) ≤ A.amp x) ∧
    (∀ h, ∀ i ∈ S, ∀ g,
      r i g ≫ₐ (A.shift h).hom = (A.shift h).hom ≫ₐ r i (g + h)) ∧
    ∀ s, ∀ i ∈ S, ∀ x ∈ A.amp (v i), (e s).hom x = r i (s i) x

variable [LengthComplete D]

/-- Mobile score expressions. The parameter bounds expression depth;
`B` is a uniform absolute score bound for the leaves only.
`η` is an absolute rank tolerance at each leaf. -/
inductive Mobile (A : Action L G X) (v : I → L) (η : ℝ) (B : ℝ) :
    ℕ → ((I → G) → Score (Sb X)) → Prop
  | leaf {f} (range : ∀ s, (f s).InRange (-B) B)
      (ge : ∀ t, Readable A v η (fun s => (f s).ge t)) : Mobile A v η B 0 f
  | succ {n f} : Mobile A v η B n f → Mobile A v η B (n+1) f
  | add {n f g} : Mobile A v η B n f → Mobile A v η B n g →
      Mobile A v η B (n+1) (fun s => f s + g s)
  | move {n f g} (hf : Mobile A v η B n f)
      {e} (he : Route A v e)
      (ge : ∀ s t, (g s).ge t = (e s).hom.push ((f s).ge t)) :
      Mobile A v η B (n+1) g

variable {A : Action L G X} {v : I → L} {η : ℝ} {B : ℝ} {m n : ℕ}
variable {f : (I → G) → Score (Sb X)}

lemma Mobile.mono (h : Mobile A v η B m f) (hm : m ≤ n) : Mobile A v η B n f := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih.succ

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
