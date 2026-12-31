module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Facets

/-!
# Positive test grid estimates

Interface supplementary to `Facets`. These two results mean different things:

* `Facets`: Given the aspect ratio bounds `SharpGrid` for a pencil's
  display, we can use a plate with certain specified repetition
  budget in the pairing technology.
* `Espalier.Law`: The same mesh has all the mass and phase properties
  of a positive test grid (quantitatively).

Workers may use conditions implying the hypotheses here without
invoking these estimates explicitly. For convenience the hypothesis
on the mesh in this file uses exactly ruler-zero origin and step
`p.step` from the plate. Estimates do **not** require the category to
be in the specific arithmetic setting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier

open DG Probe _root_.CategoryTheory

abbrev Width := Unit → ℤ
abbrev origin : Width := pt 0
abbrev last (d n : ℕ) : Width := pt (n - (d : ℤ))

/-- Minimum ratio (geometry only; does not itself fund a format). -/
def minimum (d : ℕ) : ℝ := 2000 * (d + 1)

def grid (n : ℕ) (i : Width) : Prop := 0 ≤ i () ∧ i () ≤ n

variable {C A : TriCat.{0}} (d n : ℕ)

/-- Phase bounds between objects of C and their evaluations on the two boxes.
`Ge` and `Low` mean closed bounds. -/
structure Exchanges (V : Price C) (P : Price A) (Δ : Width → C ⥤ A) (loss : ℝ) :
    Prop where
  left_lower {X t} :
    (∀ i ∈ box (one d) origin, P.Ge t ((Δ i).obj X)) → V.Ge (t - loss) X
  left_upper {X t i} :
    i ∈ box (one d) origin → V.Low t X → P.Low (t + loss) ((Δ i).obj X)
  right_lower {X t i} :
    i ∈ box (one d) (last d n) → V.Ge t X → P.Ge (t - loss) ((Δ i).obj X)
  right_upper {X t} :
    (∀ i ∈ box (one d) (last d n), P.Low t ((Δ i).obj X)) → V.Low (t + loss) X

/-- Bounds in the same directions for errors in phase. -/
structure Errors (V : Price C) (P : Price A) (Δ : Width → C ⥤ A) (loss M : ℝ) :
    Prop where
  left_lower {X t e} : 0 ≤ e →
    (∀ i ∈ box (one d) origin, P.mass (P.lower t ((Δ i).obj X)) ≤ e) →
      V.mass (V.lower (t - loss) X) ≤ M * e
  left_upper (X t) {i} :
    i ∈ box (one d) origin →
      P.mass (P.upper (t + loss) ((Δ i).obj X)) ≤ M * V.mass (V.upper t X)
  right_lower (X t) {i} :
    i ∈ box (one d) (last d n) →
      P.mass (P.lower (t - loss) ((Δ i).obj X)) ≤ M * V.mass (V.lower t X)
  right_upper {X t e} : 0 ≤ e →
    (∀ i ∈ box (one d) (last d n), P.mass (P.upper t ((Δ i).obj X)) ≤ e) →
      V.mass (V.upper (t + loss) X) ≤ M * e

structure BoundedGrid (V : Price C) (P : Price A) (Δ : Width → C ⥤ A) (M : ℝ) :
    Prop where
  phase {i} : grid n i → V.Sends P (Δ i) (d + (1 : ℝ))
  mass {i} : grid n i → ∀ X, P.mass ((Δ i).obj X) ≤ M * V.mass X
  box_mass (b : Width) (hb : b = origin ∨ b = last d n)
    {X e} (he : 0 ≤ e) :
    (∀ i ∈ box (one d) b, P.mass ((Δ i).obj X) ≤ e) → V.mass X ≤ M * e

/-- Shape after zoom to integer labels. -/
structure Geometry (w : Unit → ℂ) : Prop where
  up : w ∈ upper
  fits : d ≤ n
  onLeft : (d : ℝ) < -(w ()).re
  onRight : -(w ()).re < n - (d : ℝ)
  near (i) : grid n i → Probe.Near w i n
  left (i) : i ∈ box (one d) origin → Probe.left (one d) w (realInt i) ≤ 1/1000
  right (i) : i ∈ box (one d) (last d n) → Probe.right (one d) w (realInt i) ≤ 1/1000

section

variable {A : DGCat.{0}} [Stable A] {d : ℕ} (p : Plate d 0)

abbrev zoomed (z : ℂ) := p.zoom.param (pt z)

variable (F : C ⥤ (cat ℚ (one d) A).triCat)

/-- Projection from original category to finite probe. -/
abbrev π := F ⋙ (p.zoom.mesh (one d) A).h

/-- Readings on the projected object. -/
abbrev eval (i : Width) := π p F ⋙ tests ℤ (one d) A i

lemma eval_width (i : Width) :
    eval p F i = F ⋙ tests ℚ (one d) A (p.zoom.index i) :=
  congrArg (F ⋙ ·) (p.zoom.eval_mesh _ _ i)

lemma eval_grade (x : p.Point) :
    eval p F x.val = F ⋙ tests ℚ (one d) A (pt (p.grade x)) := by
  rw [eval_width, Plate.grade, Zoom.ints_level]
  rfl

/-- Positive grid estimates. -/
structure Estimates (P : Price A.triCat) (V : Price C) (Q : Price (cat ℤ (one d) A).triCat)
    (M : ℝ) : Prop where
  pos : 0 < M
  projection : MeshMatch V Q (π p F) (1/1000)
  bounded : BoundedGrid d p.top Q P (tests ℤ (one d) A) M
  finite : Exchanges d p.top Q P (tests ℤ (one d) A) (1/200)
  original : Exchanges d p.top V P (eval p F) (1/100)
  errors : Errors d p.top V P (eval p F) (1/100) (2000 * M)

end

/-- Criterion covering *any* sufficiently good finite mesh partner. -/
structure Law : Prop where
  shape {d K} (large : minimum d ≤ K) {p : Plate d 0} {z}
    (sharp : SharpGrid K 0 p.step p.top z) :
    Geometry d p.top (zoomed p z) ∧ ∀ i, K ≤ (zoomed p z i).im
  estimates {d K} (large : minimum d ≤ K) {p : Plate d 0} {z}
    (sharp : SharpGrid K 0 p.step p.top z)
    [PricingAPI] {A : DGCat.{0}} [Stable A] {C : TriCat.{0}}
    {P : {u : Price A.triCat // u.Complete}} {V : Price C}
    {F : C ⥤ (cat ℚ (one d) A).triCat}
    (disp : V.Display (price (one d) P (pt z)) F)
    {cost : ℝ → ℝ} (pos : ∀ R, 0 < cost R)
    {Q : Price (cat ℤ (one d) A).triCat}
    (ma : MeshAccuracy (one d) (tests ℤ (one d) A) P.val Q (zoomed p z) (1/1000) cost)
    (mm : MeshMatch (price (one d) P (zoomed p z)) Q
      ((Affine.ints Unit).res (one d) A).h (1/1000)) :
    Estimates p F P.val V Q (cost p.top)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier
