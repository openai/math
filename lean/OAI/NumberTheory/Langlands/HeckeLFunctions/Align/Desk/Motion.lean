module

import OAI.NumberTheory.Langlands.TensorIsomorphisms
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Within.Distance
public import OAI.NumberTheory.Langlands.Bind
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Trade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# Moving lattice arrays
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
open Pairing
variable {n : ℕ} {K : Kit B.k} {b : Bunch K.G.Z n} {J P : Type}
variable {d : Desk L ι J K b P} {X Y : L.Spool} {ℓ : L.H.TorsionLength}
variable {F G : J → Arith.Form X.gen} {r : ℝ} {p q : P}

@[expose] public section

/-- Motion with order bounds and controlled transverse loss. -/
structure Motion (d : Desk L ι J K b P) (ℓ : L.H.TorsionLength) {X : L.Spool}
    (F G : J → Arith.Form X.gen) (u : (Op J X)ˣ) (p q : P) (r : ℝ) : Prop where
  lower : d.m.Lower u.val p
  upper : d.m.Lower (u⁻¹).val q
  cost (j) : ℓ.Within (F j) (G j) (KEnd.iso (unitAt u j)) (r * d.weight j)

/-- Moderate lattices. -/
def Near (d : Desk L ι J K b P) (ℓ : L.H.TorsionLength) (X : L.Spool)
    (F : J → Arith.Form X.gen) : Prop :=
  ∃ c, ∀ j, ℓ.Within (F j) X.h.form (.refl _) (c * d.weight j)

lemma Near.base (d : Desk L ι J K b P) (t : ℓ.Tariff) (X : L.Spool) :
    d.Near ℓ X (fun _ => X.h.form) :=
  ⟨0, fun j => by rw [zero_mul]; exact .refl t⟩

lemma Near.tensor (t : ℓ.Tariff) (h : d.Near ℓ X F) {H} (k : d.Near ℓ Y H) :
    d.Near ℓ (X.tensor Y) (fun j => (F j).tensor (H j)) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨r,k⟩ := k
  refine ⟨c+r,fun j => ?_⟩
  have e := (h j).tensor t (k j)
  erw [IsoA.tensor_refl, Arith.Bundle.tensor_form, ← add_mul] at e
  exact e

variable {u : (Op J X)ˣ}

def padUnit (u : (Op J X)ˣ) (Y : L.Spool) : (Op J (X.tensor Y))ˣ :=
  Units.map (onOp (X.wr Y)).toMonoidHom u

lemma padUnit_val (u : (Op J X)ˣ) (Y : L.Spool) :
    (padUnit u Y).val = onOp (X.wr Y) u.val := rfl

lemma Motion.pad (t : ℓ.Tariff) (h : d.Motion ℓ F G u p q r)
    (hy : Y.Pos) (H : J → Arith.Form Y.gen) :
    d.Motion ℓ (fun j => (F j).tensor (H j)) (fun j => (G j).tensor (H j))
      (padUnit u Y) p q r := by
  refine ⟨?_,?_,fun j => ?_⟩
  · rw [padUnit_val]
    exact h.lower.later (Later.wr1 X hy)
  · change d.m.Lower (padUnit u⁻¹ Y).val q
    rw [padUnit_val]
    exact h.upper.later (Later.wr1 X hy)
  · exact (h.cost j).wr t (H j)

end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
