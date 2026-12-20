module

public import OAI.NumberTheory.RankCircuits.Bose.Device

/-! # Scalar fees -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

namespace Device

variable [CommRing A] [Algebra K A]

/-- A reader from a linear map. -/
abbrev flat (L : A →ₗ[K] K) : Reader S K A := pure L

lemma bill_flat (L : A →ₗ[K] K) (D : Device S A) :
    bill P (flat L) D = (D.map L).price P := by
  unfold bill
  refine price_eq P (.punitProd _) (fun _ _ _ h => h.2)
    (fun _ => rfl) (fun _ => zero_add _)

variable {P}

lemma Le.price {D E : Device S K} (h : Le P D E) : D.price P ≤ E.price P := by
  have := h.test (flat LinearMap.id)
  rw [bill_flat,bill_flat] at this
  exact this

lemma Same.price {D E : Device S K} (h : Same P D E) : D.price P = E.price P :=
  h.le.price.antisymm h.ge.price

variable (P)

/-- Scalar price-device: has a fixed price in all contexts. -/
structure Scalar (D : Device S A) (c : EReal) : Prop where
  bill : ∀ R, Device.bill P R D = Device.bill P R (pure 1) + c

lemma scalar_one : Scalar P (pure (1:A)) 0 :=
  ⟨fun _ => (add_zero _).symm⟩

lemma scalar_map (D : Device S K) :
    Scalar P (D.map (algebraMap K A)) (D.price P) := by
  refine ⟨fun R => ?_⟩
  unfold bill
  rw [← price_prod]
  let e : (R.X × D.X) ≃ (R.X × Unit) × D.X :=
    Equiv.prodCongr (Equiv.prodPUnit _).symm (.refl _)
  refine price_eq P e (fun _ _ _ h => ⟨⟨h.1,trivial⟩,h.2⟩) ?_ ?_
  · rintro ⟨i,x⟩
    change R.val i (algebraMap K A (D.val x)) = R.val i 1 * D.val x
    simpa [Algebra.smul_def, mul_comm] using map_smul (R.val i) (D.val x) (1:A)
  · rintro ⟨i,x⟩
    exact (congrArg (· + D.w x) (add_zero (R.w i))).symm

variable {P} {D E : Device S A} {a b : EReal}

lemma Scalar.right (h : Scalar P D a) (R) (E : Device S A) :
    Device.bill P R (E.prod D) = Device.bill P R E + a := by
  rw [bill_prod,h.bill, ← bill_prod, (prod_one ..).test]

lemma Scalar.left (h : Scalar P D a) (R) (E : Device S A) :
    Device.bill P R (D.prod E) = Device.bill P R E + a := by
  rw [(prod_comm ..).test,h.right]

lemma Scalar.prod (h : Scalar P D a) (i : Scalar P E b) :
    Scalar P (D.prod E) (a+b) := by
  exact ⟨fun _ => by rw [i.right,h.bill,add_assoc]⟩

lemma Scalar.same (h : Scalar P D a) (i : Same P D E) : Scalar P E a :=
  ⟨fun _ => by rw [← i.test,h.bill]⟩

lemma Scalar.map [CommRing B] [Algebra K B] (h : Scalar P D a) (f : A →ₐ[K] B) :
    Scalar P (D.map f) a := by
  refine ⟨fun R => ?_⟩
  rw [← (show Same P ((pure 1).map f) (pure 1) from
    same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_one f) (fun _ => rfl)).test]
  exact h.bill (R.map fun l => l.comp f.toLinearMap)

end Device
