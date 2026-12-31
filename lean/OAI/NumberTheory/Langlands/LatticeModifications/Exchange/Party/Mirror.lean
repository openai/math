module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Dance
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts

/-!
# Reading cuts on a mosaic
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party

open Pair Rink
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type} {x : Hall S} {y : Hall S} (g : Game x y M ι)

theorem shows_pack {I : Type} [Finite I] (a : I → y.ix)
    {U V} (v : Fans (rack a) U V)
    (s : S) {Z} (f : Mor Z (y.w s))
    (h : ∀ i, Shows (y := y) (u := a i) (V i) s f) :
    Shows (y := y.batch) (u := pack a) U s f := by
  refine ⟨Atom.Pos.sum (fun i => (h i).1), ?_, ?_⟩
  · exact (bipro.monic_map_iff (fun i => (y.view (a i)).map f)).mpr (fun i => (h i).2.1)
  have e : Lines ((splitY a s).map y.real)
      (Rack.std (fun i => y.view (a i) (y.w s)))
      ((y.batch.atom (pack a)).run s).hom
      (fun i => ((y.atom (a i)).run s).hom) :=
    ⟨Atom.weigh_proj (fun i => y.atom (a i)) s, Atom.incl_weigh _ _⟩
  rw [← IsoA.pull_eq_push]
  apply Fans.unique (e.pull (Rack.lines_std (fun i => (y.view (a i)).map f)).range)
  have eq (i) : ((y.atom (a i)).run s).hom.pull ((y.view (a i)).map f).range =
      y.real.sub (pad s (V i)) := by
    rw [IsoA.pull_eq_push]
    exact (h i).2.2
  rw [funext eq]
  exact (padY a s v).map y.real

variable {τ : Type} [Finite τ] {dim : τ → ℕ} {p : Panel dim}
  (m : Mosaic y p) (b : Budget)

abbrev tiles (l : p.Label) (i : Panel.Index b l) := m.tile (Panel.entry b l i)

variable (c : ∀ j, Sb (y.wire (m.tile j)))

def facets (l : p.Label) : Sb (w (pack (tiles m b l))) :=
  Sb.prodPi (fun i => c (Panel.entry b l i))

theorem facets_fans (l : p.Label) :
    Fans (rack (tiles m b l)) (facets m b c l)
      (fun i => c (Panel.entry b l i)) :=
  Rack.fans_std _

variable (P : Price y.cat)

abbrev tilesCut : Cut (m.booth b P) := facets m b c

theorem encloses_tiles (hy : y.batch.Good) (s : S)
    {Z} (f : Mor Z (y.w s)) (h : ∀ j, Shows (c j) s f) :
    encloses (tilesCut m b c P) s f := by
  have hp := fun (l : p.Label) =>
    shows_pack (tiles m b l) (facets_fans m b c l) s f (fun _ => h _)
  refine ⟨⟨?_, ?_, fun l => (hp l).2.1⟩, fun l => (hp l).2.2⟩
  · exact fun l => (hp l).1
  · exact fun l => (hy.atom ((m.booth b P).idx l)).pos s

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party
