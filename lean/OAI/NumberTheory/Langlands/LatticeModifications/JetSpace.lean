module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Ring
public import OAI.NumberTheory.Langlands.AG.Gr.Basic

/-!
# Jet groups

The space `jet p k n E l` is the ordinary Witt jet group of level `l`
(also allowing `l = ∞`). In Paper 4 we use the perfection of this space as well.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

/-- The group of changes of frame modulo truncation at level `l`. -/
def jet (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (n : ℕ) (E : Type) (l : ℕ∞) :
    Space k where
  obj A := Gauge n E (JetRing p l A)
  map f := Gauge.map (JetRing.map f.hom.toRingHom)
  map_id {A} x := by
    change Gauge.map (JetRing.map (RingHom.id A)) x = x
    rw [JetRing.map_id, Gauge.map_id_apply]
  map_comp f g x := by
    change Gauge.map (JetRing.map (g.hom.toRingHom.comp f.hom.toRingHom)) x = _
    rw [JetRing.map_comp]
    exact Gauge.map_comp_apply ..

namespace jet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] {n : ℕ} {E : Type} {l m : ℕ∞}

instance : Gr (jet p k n E l) where
  group A := inferInstanceAs (Group (Gauge n E (JetRing p l A)))
  base_mul _ _ _ := map_mul (Gauge.map _) _ _

lemma map_def {A B : CommAlgCat.{0} k} (f : A ⟶ B) (x : (jet p k n E l) A) :
    (jet p k n E l).map f x = Gauge.map (JetRing.map f.hom.toRingHom) x := rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Lower the precision. -/
def lower (h : l ≤ m) : jet p k n E m ⟶ jet p k n E l where
  app := Gauge.map (JetRing.lower h)
  naturality f x := by
    simp only [map_def, ← Gauge.map_comp_apply]
    rw [show (JetRing.lower (p := p) h).comp (JetRing.map f.hom.toRingHom) =
        (JetRing.map f.hom.toRingHom).comp (JetRing.lower h) from
      RingHom.ext fun _ => JetRing.lower_map ..]

lemma lower_isHom (h : l ≤ m) : Gr.IsHom (lower (p := p) (k := k) (n := n) (E := E) h) :=
  ⟨fun _ _ => map_mul (Gauge.map _) _ _⟩

lemma lower_app (h : l ≤ m) {A : CommAlgCat.{0} k} (x : (jet p k n E m) A) :
    (lower h).app x = Gauge.map (JetRing.lower h) x := rfl

lemma lower_refl : lower le_rfl = 𝟙 (jet p k n E l) := by
  ext A x
  rw [lower_app, show JetRing.lower le_rfl = .id (JetRing p l A) from
    RingHom.ext JetRing.lower_refl]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma lower_comp {r : ℕ∞} (h : l ≤ m) (h' : r ≤ l) :
    (lower h ≫ lower h' : jet p k n E m ⟶ _) = lower (h'.trans h) := by
  ext A x
  simp only [Space.comp_app, lower_app, ← Gauge.map_comp_apply]
  rw [show (JetRing.lower (p := p) (R := A) h').comp (JetRing.lower h) =
      JetRing.lower (h'.trans h) from RingHom.ext fun _ => JetRing.lower_lower h' h _]

end OAI.NumberTheory.Langlands.LatticeModifications.jet
