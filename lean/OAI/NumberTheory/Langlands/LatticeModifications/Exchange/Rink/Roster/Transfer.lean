module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Roster
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Ice
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Graph
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Insert
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize

/-!
# Transferring arrows to the offers

Arrows from either axis transport compatibly. For X we construct
a morphism upstairs in the Y category, using a booth with Welcomes.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Roster

open Pair
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {x : Hall S} {y : Hall S}
  {d : Deal y x M} {Ω : M} (R : Roster d Ω)
  {b : Booth y}

private theorem paste {E : Ac} {X Y Z A B C : E}
    {f : Mor X Y} {g : Mor Y Z} {i : Mor A B} {j : Mor B C}
    {s : Mor X A} {t : Mor Y B} {u : Mor Z C}
    (a : f ≫ₐ t = s ≫ₐ i) (b : g ≫ₐ u = t ≫ₐ j) :
    (f ≫ₐ g) ≫ₐ u = s ≫ₐ i ≫ₐ j := by
  rw [Mor.seq_assoc, b, ← Mor.seq_assoc, a, Mor.seq_assoc]

theorem y_matches (hb : b.Good) (j : x.ix) (t : b.shape.Test) (k : ℕ) :
    R.Matches (i := b.idx _) (i' := b.idx _) (b.edge t k ▷ₐ x.wire j)
      ((ice b).edge (R.tgt j) t k) := by
  intro a
  let A := y.atom (b.idx (b.shape.atTerm t k))
  let B := y.atom (b.idx (b.shape.atTerm t (k+1)))
  let s := x.wire j
  have h : (A.run s).hom ≫ₐ (ice b).edge (y.w s) t k =
      y.real.map (b.edge t k ▷ₐ s) ≫ₐ (B.run s).hom :=
    hb.edge s t k
  exact paste h ((ice b).edge_natural (R.arrow j a) t k)

variable [LengthComplete y.coeff]
  {j j' : x.ix} (f : Mor (x.wire j) (x.wire j'))

private theorem match_at (i : y.ix)
    (hf : ∀ a, d.ker i j a ≤ (y.wire i ◁ₐ f).pull (d.ker i j' a)) :
    ∃ g, R.Matches (y.wire i ◁ₐ f) g := by
  have h := (R.asm i j').pre (y.real.map (y.wire i ◁ₐ f))
    (L := fun a => y.real.sub (d.ker i j a)) (fun a => by
      rw [← R.hall.scale.exact.sub_push]
      exact y.real.sub_mono (Mor.push_le_iff.mpr (hf a)))
  exact ⟨_, (R.asm i j).extend h⟩

theorem transfer (hb : b.Good) (hw : (ice b).Welcomes)
    (hf : ∀ l a, d.ker (b.idx l) j a ≤
      (y.wire (b.idx l) ◁ₐ f).pull (d.ker (b.idx l) j' a)) :
    ∃ t : Mor (R.tgt j) (R.tgt j'), ∀ l,
      R.Matches (y.wire (b.idx l) ◁ₐ f) (((ice b).eval l).map t) := by
  choose g hg using fun l => match_at R f _ (hf l)
  refine (graph_lift (G := ice b) hb.projects.good hw (R.pos j b) (R.pos j' b)
    (R.arrow j) (fun a => y.w.map f ≫ₐ R.arrow j' a) g (fun _ => hb.pos _) ?_ ?_).imp
      (fun t ht l => by exact (ht l).symm ▸ hg l)
  · intro l S h
    exact (R.asm (b.idx l) j).generates S fun a => (Mor.range_seq_le ..).trans (h a)
  · intro l a
    apply ((y.atom (b.idx l)).run (x.wire j)).hom_isIso.cancel_left.mp
    refine ((Mor.seq_assoc _ _ _).symm.trans ?_)
    exact (hg l a).trans (before_output (b.idx l) f _)

variable {R}

omit [LengthComplete y.coeff] in
theorem Matches.complex {j'' : x.ix} {i : y.ix} {f : Mor (x.wire j) (x.wire j')}
    {g : Mor (x.wire j') (x.wire j'')} {s : Mor _ _} {t : Mor _ _}
    (hf : R.Matches (y.wire i ◁ₐ f) s)
    (hg : R.Matches (y.wire i ◁ₐ g) t) (h : f ≫ₐ g = 0) :
    s ≫ₐ t = 0 := by
  refine (R.asm i j).ext (fun a => ?_)
  rw [← Mor.seq_assoc, hf a, Mor.seq_assoc, hg a, ← Mor.seq_assoc, ← AF.map_seq]
  change y.real.map ((tLeft _).map _ ≫ₐ (tLeft _).map _) ≫ₐ _ = _
  rw [← AF.map_seq, h]
  simp

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Roster
