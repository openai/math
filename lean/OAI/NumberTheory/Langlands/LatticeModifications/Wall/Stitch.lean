module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Audible
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Reflect the Joins condition across a family.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG CategoryTheory Profile Exchange

namespace Stitch

variable {I : Type}
section
variable {A : Type} {B : I → Type} [CommRing A] [∀ i, CommRing (B i)]
  (φ : (i : I) → A →+* B i)
  (mono : ∀ x y : A, (∀ i, φ i x = φ i y) → x = y)
  {n : ℕ} {E : Type}

include mono

lemma matrix {x y : MatFamily n E A}
    (h : ∀ i, MatFamily.map (φ i) x = MatFamily.map (φ i) y) : x = y := by
  ext e i j
  exact mono _ _ (fun k => congrArg (fun z => z e i j) (h k))

lemma gauge {x y : Gauge n E A}
    (h : ∀ i, Gauge.map (φ i) x = Gauge.map (φ i) y) : x = y := by
  ext e i j
  exact mono _ _ (fun k => congrArg (fun z => (z e).val i j) (h k))

lemma valid {d : Square n E A} {x y : Step n E} {a b : A}
    (h : ∀ i, (d.map (φ i)).Valid x y (φ i a) (φ i b)) :
    d.Valid x y a b := by
  apply matrix φ mono
  intro i
  simpa only [Square.Valid, Square.map, Gauge.matrix_map, map_mul, Step.map_shrink] using h i

lemma joins {P : Profile n E} (t : P.Tip) {q : P.Panel → A}
    {x : P.VertexData A} {y : t.dst.VertexData A}
    {q' : ∀ i, P.Panel → B i}
    (e : ∀ i j, φ i (q j) = q' i j)
    (h : ∀ i, t.Joins (q' i) (VertexData.map (φ i) x) (VertexData.map (φ i) y)) :
    t.Joins q x y where
  cold j hj := gauge φ mono fun i => by simpa only [VertexData.beam_map] using (h i).cold j hj
  aux j := gauge φ mono fun i => (h i).aux j
  valid ht := valid φ mono fun i => by
    rw [e,e,← t.square_map]
    exact (h i).valid ht

end

end Stitch

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle} {m : ℕ∞} {I : Type}
  {A : R.Alg} {B : I → R.Alg}

lemma stitch [PerfectRing A R.p]
    (φ : ∀ i, A ⟶ B i) (mono : ∀ x y : A, (∀ i, φ i x = φ i y) → x = y)
    {q : S.inputs A} {x : S.atlas m A} {y : r.dst.atlas m A}
    (h : ∀ i, r.Joins (S.inputs.map (φ i) q)
      ((S.atlas m).map (φ i) x) ((r.dst.atlas m).map (φ i) y)) :
    r.Joins q x y := by
  intro j
  refine Stitch.joins (fun i => R.jetMap m (φ i)) ?_ _ ?_ (fun i => h i j)
  · intro u v e
    ext k hk : 1
    apply (ConcreteCategory.bijective_of_isIso (core.proj R.p A)).injective
    apply mono
    intro i
    change (core.proj R.p A ≫ φ i) _ = (core.proj R.p A ≫ φ i) _
    rw [← core.map_proj]
    exact congrArg (core.proj R.p _) (by
      have z := congrArg (fun w => JetRing.coeff w k hk) (e i)
      simp only [Ground.jetMap,JetRing.coeff_map] at z
      exact z)
  · intro i u; exact R.map_tag ..

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
