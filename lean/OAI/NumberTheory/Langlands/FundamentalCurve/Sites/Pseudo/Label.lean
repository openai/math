module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Universal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.Total

/-!
# Labelling diagrams of displays by group transports
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k]
variable {C : Type} [SmallCategory C] (P : Pseudo k C) {i j l : C}

/-- Transport at each node with forward gauges over group homomorphisms,
compatible with the diagram compositors. -/
structure Label (G : C → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] where
  T (i : C) : TransLaw (P.obj i) (G i)
  forward {i j : C} (f : i ⟶ j) : G i →ₜ* G j
  forward_id {i : C} (x) : forward (𝟙 i) x = x
  forward_comp {i j l : C} (f : i ⟶ j) (g : j ⟶ l) (x) :
    forward (f ≫ g) x = forward g (forward f x)
  gauge {i j : C} (f : i ⟶ j) :
    ((T i).push (forward f)).Hom ((T j).pull (P.map f))
  gauge_id {i : C} (X : (P.obj i).Test) (x) :
    (gauge (𝟙 i)).val X x = (T i).trans (P.unit X) x
  gauge_comp {i j l : C} (f : i ⟶ j) (g : j ⟶ l) {h} (e : f ≫ g = h) (X : (P.obj i).Test) (x) :
    (gauge h).val X x = (T l).trans (P.mult f g e X) x *
      (gauge g).val ((P.map f).obj X) x * forward g ((gauge f).val X x)

namespace Label

variable {P} {G : C → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  (L : P.Label G)

def Universal : Prop := ∀ i, Sites.Universal (L.T i)

attribute [simp] forward_id forward_comp gauge_id

theorem gauge_natural (f : i ⟶ j) {X Y : (P.obj i).Test} (a : X ⟶ Y) (x) :
    (L.gauge f).val X x * L.forward f ((L.T i).trans a x) =
      (L.T j).trans ((P.map f).map a) x * (L.gauge f).val Y (locMap a x) :=
  (L.gauge f).natural ..

variable [∀ i, IsTopologicalGroup (G i)] {X Y Z : P.total.Test}

/-- Label a general arrow in the total category, in transport (pullback)
direction, with values in the target's group. -/
def lab (a : X ⟶ Y) : C(X.base.space, G Y.data.idx) :=
  ((L.gauge a.idx).val X.data.fiber)⁻¹ * (L.T _).trans a.val

theorem lab_def (a : X ⟶ Y) (x) :
    L.lab a x = ((L.gauge a.idx).val X.data.fiber x)⁻¹ * (L.T _).trans a.val x := rfl

theorem lab_arr (f a) (x) : L.lab (arr f a : X ⟶ Y) x =
    ((L.gauge f).val X.data.fiber x)⁻¹ * (L.T _).trans a x := rfl

@[simp]
theorem lab_id (X : P.total.Test) (x) : L.lab (𝟙 X) x = 1 := by
  rw [id_def, lab_arr, gauge_id, inv_mul_cancel]

@[simp]
theorem lab_shift (f : i ⟶ j) (A) (x) :
    L.lab (P.shift f A) x = ((L.gauge f).val A x)⁻¹ := by
  rw [shift, lab_arr, TransLaw.trans_id, mul_one]

@[simp]
theorem lab_incl {A B : (P.obj i).Test} (a : A ⟶ B) (x) :
    L.lab ((P.incl i).map a) x = (L.T i).trans a x := by
  rw [incl_map_def, lab_arr, gauge_id, TransLaw.trans_comp, inv_mul_cancel_left]
  simp [locMap]

@[simp]
theorem lab_comp (a : X ⟶ Y) (b : Y ⟶ Z) (x) :
    L.lab (a ≫ b) x = L.forward b.idx (L.lab a x) * L.lab b (locMap a x) := by
  have e : locMap (P.mult a.idx b.idx rfl X.data.fiber) x = x := by simp [locMap]
  have e' : locMap a x = locMap a.val x := rfl
  rw [comp_def _ _ rfl, lab_arr, L.gauge_comp _ _ rfl, TransLaw.trans_comp, e,
    TransLaw.trans_comp, locMap_map, lab_def, lab_def, map_mul, map_inv, e']
  have h := L.gauge_natural b.idx a.val x
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [mul_left_cancel_iff, inv_mul_eq_iff_eq_mul, ← mul_assoc _ ((L.forward b.idx) _), h,
    mul_assoc, mul_inv_cancel_left]

end Label
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo

