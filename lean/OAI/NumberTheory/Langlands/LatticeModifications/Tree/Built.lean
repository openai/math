module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.API

/-!
# Quotient on an arbitrary tree

This file gets the full tree statement from the inductive API.
Trees are as in P4 `trees:data`: at each step join a fresh vertex
and either stay put or move to that vertex.

The predicate `Built` says the active row and stencil come from such
a tree. The row starts as the identity, then is formed from the active
arrows of each new edge, accumulating a product of mask spaces.
The stencil has, for each edge and each tuple of other masks, a line
specifying the required factorization. It may depend on the final test;
effectively we propagate the test labels backwards and the one-edge
constraints (i.e., edge rows tensored with passive wires) forwards.

Numbers satisfying the room assumptions can be recorded directly
in the thresholds l/l' in `Built` and in the cutpoint c of each edge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree

open CategoryTheory

inductive Built :
    {S : Type} → {w : S → ℝ} →
    {V : Ac.{0}} → [Abel V] → [Measured V] → [LengthComplete V] →
    (X : Node w V) → (l : ℝ) →
    {M : Type} → {A E : X.Act} → (M → (A ⟶ E)) →
    (∀ s, l < w s → Stencil (X.val s A) M) → Prop
  /-- Base vertex with ordinary source A. -/
  | root {S : Type} {w : S → ℝ} {V : Ac.{0}} [Abel V] [Measured V] [LengthComplete V]
      {X : Node w V} {l : ℝ} {A : X.Act}
      (ordinary : ∀ s, l < w s → X.Pure s A) :
      Built X l (start A) (fun _ _ => .empty)
  /-- Attach a new edge (in either orientation). -/
  | join {S T : Type} {w : S → ℝ} {v : T → ℝ}
      {V W : Ac.{0}} [Abel V] [Measured V] [LengthComplete V]
      [Abel W] [Measured W] [LengthComplete W]
      {X : Node w V} {Y : Node v W} {l l' : ℝ} {M N : Type} {A E : X.Act} {B : Y.Act}
      {r : M → (A ⟶ E)} {st : ∀ s, l < w s → Stencil (X.val s A) M}
      (prev : Built X l r st)
      (G : X.Act ⥤ Y.Act) (g : N → (B ⟶ G.obj A))
      {Seed : ℝ → X.Act → Prop} {d : ℕ} (basis : X.Basis Seed d)
      (e : ∀ t, l' < v t → Edge X Y G t N)
      (i : ∀ t ht, IsoA (Y.val t B) ((e t ht).F (X.val (e t ht).s A)))
      (lift : ∀ t ht, (e t ht).Lift (i t ht) g)
      (law : ∀ t ht, ∃ c, l < c ∧ (e t ht).Law Seed c) :
      Built Y l' (attach G g r) (fun t ht =>
        (e t ht).attach (i t ht) (st (e t ht).s (by
          obtain ⟨c, lc, ec⟩ := law t ht
          exact lc.trans_le ec.room)))

/-- P4 `trees:quotient`: at any final test satisfying the room
requirement,

* Both ordinary source and final value are concentrated in degree
  zero, and the final maps jointly generate.
* Composition with those maps identifies maps out of the final value
  with families factoring along every edge; in fact this remains true
  after bounded exact change to any complete coefficient heart. -/
def QuotientTheorem : Prop :=
  ∀ {S : Type} {w : S → ℝ} {V : Ac.{0}} [Abel V] [Measured V] [LengthComplete V]
    {X : Node w V} {l : ℝ} {M : Type} {A E : X.Act} {r : M → (A ⟶ E)}
    {st : ∀ s, l < w s → Stencil (X.val s A) M},
    Built X l r st → ∀ s hs,
      X.Good r s ∧ (st s hs).Presents (X.row r s)

theorem API.treeQuotient (a : API) : QuotientTheorem := by
  intro S w V ab me lc X l M A E r st h
  induction h with
  | root ordinary =>
      exact fun s hs => a.start (ordinary s hs)
  | join _ G g basis e i lift law ih =>
      intro t ht
      obtain ⟨c, hroom, hvalid⟩ := law t ht
      have step := (a.edge basis hvalid hroom).step
        (fun s hs => (ih s hs).1) (lift t ht)
      exact ⟨step.good, step.presents (ih _ (hroom.trans_le hvalid.room)).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Tree
