module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bounded
import OAI.NumberTheory.Langlands.LatticeModifications.Tube
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.ProperDescent

/-! Translation bound controls the reach of specializations. -/
@[expose] public section
noncomputable section
open CategoryTheory Set
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {X : Space k} {σ : Equiv.Perm E} {w : List (Step n E)}
  {a : ℕ}

variable [Finite E]

def marked.disc (a : ℕ) : Set (marked p k σ w).Pt :=
  range (ptMap (bounded.ι p k σ w a))

variable (p k n E) in
class MarkCover : Prop where
  cover (σ : Equiv.Perm E) (w : List (Step n E)) :
    ∃ a, ∀ x : (marked p k σ w).Pt, ∃ j, ptMap (marked.translate j w) x ∈ marked.disc a

namespace marked

open Langlands

lemma disc_closed : IsClosed (disc (p := p) (k := k) (w := w) (σ := σ) a) :=
  piece_closed.pt.isClosed_range

open latSpace
variable {x : (marked p k σ w).Pt} {b : ℕ}

lemma bound_overlap (hx : x ∈ disc a) {j}
    (hy : ptMap (marked.translate j w) x ∈ disc b) : j.gauge.Bounded (↑(a+b : ℕ)) := by
  let A := unitAlg k
  let s := toPt (Spec A) ≫ stdHom p k n E
  let T := tube (s ≫ latSpace.translate j) s (a+b)
  have h : ClosedImm T.ι := tube_closed _ (fun _ => latSpace.translate_std j)
  suffices Nonempty T.space.Pt by
    have : IsIso T.ι := h.isIso_of_reduced (PerfectLocal.perfectPresentation p _).reduced
      (fun z => ⟨this.some, (ptSpec A).injective (Subsingleton.elim ..)⟩)
    exact (within_translate_iff ..).mp ((inv T.ι).app (𝟙 A)).property
  obtain ⟨z, rfl⟩ := hx
  rw [← ptMap_comp] at hy
  change z ∈ ptMap _ ⁻¹' range _ at hy
  rw [← (pb.isPullback ..).range_ptMap] at hy
  obtain ⟨u,_⟩ := hy
  cases u with
  | point _ w q =>
    refine ⟨point (X := T.space) ⟨unitMap _, ?_⟩ q⟩
    rcases w with ⟨⟨⟨x,hx⟩, y, hy⟩, e⟩
    change (marked.translate j _).app x = y at e
    subst y
    exact ((Within.symm hx).map (shrinkHom_translate j)).trans hy

omit [Finite E] in
lemma disc_exists (x : (marked p k σ w).Pt) : ∃ a, x ∈ disc a := by
  cases x with
  | point _ x q =>
    obtain ⟨a,h⟩ := piece_covers x
    exact ⟨a, point ⟨x,h⟩ q, rfl⟩

omit [Finite E] in
lemma disc_mono (le : a ≤ b) (hx : x ∈ disc a) : x ∈ disc b := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨ptMap (bounded.expand p k σ w le) y, by rw [← ptMap_comp, bounded.expand_ι]⟩

lemma reach [MarkCover p k n E] (a : ℕ) : ∃ b,
    ∀ x y : (marked p k σ w).Pt, x ⤳ y → y ∈ disc a → x ∈ disc b := by
  obtain ⟨c,h⟩ := MarkCover.cover (p := p) (k := k) σ w
  refine ⟨c+(a+c), fun x y e hy => ?_⟩
  obtain ⟨j,hj⟩ := h x
  have ha : j.Allows c (c+(a+c)) :=
    ⟨_, bound_overlap hy ((e.map (continuous_ptMap _)).mem_closed disc_closed hj), le_rfl⟩
  obtain ⟨z,hz⟩ := hj
  refine ⟨ptMap (bounded.translate w ha.inv) z, ?_⟩
  rw [← ptMap_comp, bounded.translate_ι, ptMap_comp, hz,
    ← ptMap_comp, ← marked.translate_mul, inv_mul_cancel, marked.translate_one]
  exact ptMap_id _

end marked
end OAI.NumberTheory.Langlands.LatticeModifications
