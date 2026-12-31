module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Tilt
public import OAI.NumberTheory.Langlands.LatticeModifications.WidenBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Widening.Corner
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Glide
import OAI.NumberTheory.Langlands.BenchFare

/-!
# Transporting angled plays through width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Widening

open DG _root_.CategoryTheory Chord PIT Lab Widen

variable {ι : Type} {L : Lab ι} {v : ι → ℝ} {b c : ℕ}

private lemma cost {W : L.Venue} {s : Streak W.C} (p : W.P.Bench b)
    (w : Runs W s v) (t : I) {z} (hz : z ∈ L.tube)
    (hz' : z - rc ((t.val : ℝ) • v) ∈ L.tube) (x) :
    (W.P.price z).Z ((s.obj t).ob x) = (W.P.price (z - rc ((t.val : ℝ) • v))).Z x := by
  have f := Chart.Quotes.open_fare (F := (s.obj t).h) (w t z (L.tube_subset_ctube hz))
    p p hz' hz x
  rw [one_smul] at f
  exact congrArg Fare.Z f

variable {G : Graph} {D : Type} [AddCommGroup D] {eff : D → Prop} {u : Tilt eff}
    {S T : Bedplate L (G.box (relief eff))}
    {r : ℝ} {θ : S.C ⟶ T.C}
    {A : Streak S.C} {B : Streak T.C}
    (h : S.Widening T r θ)
    (a : S.venue.P.Bench b) (l : T.venue.P.Bench c)
    (s : Runs S.venue A v) (t : Runs T.venue B v)

private lemma square_seg (B : Streak T.C) {x y : (G.box (relief eff)).Rep T.C.Obj}
    (q : x ⟶ y) (p : Seg) (i) :
    (B.obj p.l).h.map (q.app i) ≫ ((B.on y).seg p).app i =
      ((B.on x).seg p).app i ≫ (B.obj p.r).h.map (q.app i) :=
  ((underlying T.C T.C).map (B.seg p)).naturality _

include h a l s t in
lemma guides (m : u.Guides A S.gen) (n : u.Guides B T.gen) :
    u.Guides B (S.gen.post θ.h) := by
  obtain ⟨q, k⟩ := h.pinned
  obtain ⟨f⟩ := m
  obtain ⟨g⟩ := n
  have e (j : I) : ∃ u' : (B.on (S.gen.post θ.h)).obj j ≅
      (S.gen.post θ.h).pre (u.turn G j), ∀ i,
      (B.obj j).h.map (q.app i) ≫ u'.hom.app i =
        (g.app j).hom.app i ≫ q.app ((u.turn G j).obj i) := by
    refine h.turn (f := B.obj j) (g := A.obj j) k ?_ (g.app j) (f.app j)
    intro z hz
    have hz' : z - rc ((j.val : ℝ) • v) ∈ L.tube := by
      apply (glide_tube (v := v) (t := j)).mp
      simpa [glide] using hz
    exact ⟨_, hz', cost l t _ hz hz', cost a s _ hz hz'⟩
  choose i hi using e
  refine ⟨⟨i, fun p x => ?_⟩⟩
  apply h.turn_cancel (f := B.obj p.l) k (g.app p.l)
  erw [← Category.assoc, square_seg (T := T), Category.assoc, hi,
    ← Category.assoc, g.nat, Category.assoc, q.naturality,
    ← Category.assoc, ← hi, Category.assoc]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Widening
