module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Slices
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Cold
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Propagation of cell separation to bundle inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith _root_.MeasureTheory
open scoped Ac

variable {R S : Arith}

/-- Can reach all bundles from W (e.g., wires) via intervals. -/
def Reach {I : Type} (W : I → R.Bundle) : Prop :=
  ∀ (p : R.Bundle → Prop), (∀ i, p (W i)) →
    (∀ (X Y Z : R.Bundle) (i : Mor X.obj Y.obj) (j : Mor Y.obj Z.obj),
      ShortExactA i j → p Y → p X ∧ p Z) → ∀ X, p X

variable {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]

structure BaseTrack (R S : Arith) where
  bundle (X : R.Bundle) : S.Bundle
  map {X Y : R.Bundle} (f : Mor X.obj Y.obj) : Mor (bundle X).obj (bundle Y).obj
  exactC {X Y Z : R.Bundle} {i : Mor X.obj Y.obj} {j : Mor Y.obj Z.obj} :
    ShortExactA i j → ShortExactA (map i) (map j)

def via {H : Arith} (j : R.AddMap H) (i : H.AddMap S) : BaseTrack R S where
  bundle X := i.bundle (j.bundle X)
  map f := i.c.map (j.c.map f)
  exactC s := i.exactC (j.exactC s)

/-- Family of cell quotient arrows. -/
structure Drum (G : Type) (a : BaseTrack R S) where
  b (e : Set G) : R.AddMap S
  r (X : R.Bundle) (e : Set G) : Mor (a.bundle X).obj ((b e).bundle X).obj

namespace Drum

open MeasureTheory.Langlands

variable {a : BaseTrack R S} (d : Drum G a)

abbrev roll (X : R.Bundle) : Slices G (a.bundle X) :=
  ⟨fun e => (d.b e).bundle X, d.r X⟩

structure Even : Prop where
  natural {X Y : R.Bundle} (f : Mor X.obj Y.obj) {e} : Thin e →
    a.map f ≫ₐ d.r Y e = d.r X e ≫ₐ (d.b e).c.map f
  rank (X : R.Bundle) {e} : Thin e →
    ((d.b e).bundle X).rank = (haarProb G).real e * (a.bundle X).rank
  nested (X : R.Bundle) {e e'} : Thin e → Thin e' → e' ⊆ e →
    ∃ g, d.r X e ≫ₐ g = d.r X e'

abbrev Valid : Prop := ∀ X, (d.roll X).Valid
abbrev Stops (c : Frost S) (X : R.Bundle) (e : Set G) : Prop :=
  c.Stops ((d.roll X).chop e)

variable {d} (h : d.Even) {X Y : R.Bundle} {e : Set G}

namespace Even
include h

lemma cancel (X : R.Bundle) (t : Thin e) :
    (a.bundle X).rank =
      (((d.roll X).Y e).bip ((d.roll X).Y eᶜ)).rank :=
  by
    change _ = S.rank (bip _ _)
    rw [S.rank_bip,show S.rank _ = _ from h.rank X t,
      show S.rank _ = _ from h.rank X t.compl]
    rw [← add_mul,measureReal_add_measureReal_compl t.measurableSet]
    simp

lemma chop (f : Mor X.obj Y.obj) (t : Thin e) :
    Patch (a.map f) (bip.map ((d.b e).c.map f) ((d.b eᶜ).c.map f))
      ((d.roll X).chop e) ((d.roll Y).chop e) := by
  apply bip.ext_in
  · simpa [Slices.chop] using (h.natural f t).symm
  · simpa [Slices.chop] using (h.natural f t.compl).symm

lemma propagate {I : Type} {W : I → R.Bundle} (r : Reach W)
    {c : Frost S} (t : Thin e) (k : ∀ x, d.Stops c (W x) e) :
    ∀ X, d.Stops c X e := by
  refine r _ k fun X Y Z i j s w => ?_
  have v := (d.b e).exactC s
  have u := (d.b eᶜ).exactC s
  have y := bip.epic_map v.epic u.epic
  exact ⟨Frost.Stops.left w (h.chop i t) (h.chop j t) (a.exactC s)
    ⟨bip.monic_map v.monic u.monic,bip.exact_map v.exact u.exact,y⟩ (h.cancel Z t),
    Frost.Stops.go w (h.chop j t) y⟩

lemma valid (stop : ∀ X e, Thin e → ∃ c, d.Stops c X e) : d.Valid :=
  fun X => {
    both := fun {e} t => by
      obtain ⟨_,g⟩ := stop X _ t
      have r := Frost.Stops.iso g (h.cancel X t)
      rw [Slices.chop,Bundle.map_lift] at r
      exact r
    nested := fun {e u} t k l => by
      obtain ⟨g,z⟩ := h.nested X t k l
      exact ⟨_, (Bundle.map_seq ..).symm.trans
        (congrArg ((a.bundle X).map ((d.b u).bundle X)) z)⟩
    rank := h.rank X
  }

lemma slide (v : d.Valid) (f : Mor X.obj Y.obj) (t : Thin e) :
    let g := (a.bundle X).map (a.bundle Y) (a.map f)
    Patch g g ((d.roll X).filter e) ((d.roll Y).filter e) := by
  apply (v X).slide (v Y) t
  intro e t
  exact ⟨_,(Bundle.map_seq ..).symm.trans
    ((congrArg ((a.bundle X).map ((d.b e).bundle Y)) (h.natural f t)).trans
      (Bundle.map_seq ..))⟩

end Even
end Drum
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
