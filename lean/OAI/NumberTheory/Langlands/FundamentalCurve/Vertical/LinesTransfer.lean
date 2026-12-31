module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Witness
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.WitnessLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MinusProof

/-!
# Line laws follow at any realization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

private theorem lub_pair {U V : Type} [Preorder U] [Preorder V] {f : U → V}
    (h : ∀ x y, f x ≤ f y ↔ x ≤ y) {a b c : U} (k : IsLUB {f a,f b} (f c)) :
    IsLUB {a,b} c := by
  constructor
  · rintro _ (rfl|rfl) <;> exact (h ..).mp (k.1 (by simp))
  · intro x hx
    exact (h ..).mp (k.2 (by rintro _ (rfl|rfl) <;> exact (h ..).mpr (hx (by simp))))

private theorem glb_pair {U V : Type} [Preorder U] [Preorder V] {f : U → V}
    (h : ∀ x y, f x ≤ f y ↔ x ≤ y) {a b c : U} (k : IsGLB {f a,f b} (f c)) :
    IsGLB {a,b} c :=
  @lub_pair Uᵒᵈ Vᵒᵈ inferInstance inferInstance f (fun x y => h y x) a b c k

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}

theorem Scene.lines {e : T.Active y} (d : e.Diagonal) [d.Good]
    {L : T.Level} {a : Mode} (S : Scene y L a)
    (r : BasedMap S.F e.F) (hc : r.CutExact)
    (h : ∀ p, r.unitForm (S.line p) = witnessLine d p.pat) :
    S.Lines := by
  have hin : Function.Injective r.unitForm := fun x y k =>
    ((hc.le_unit ..).mp k.le).antisymm ((hc.le_unit ..).mp k.ge)
  constructor
  · apply hin
    rw [h, Label.zero_pat, witnessLine_zero, r.unitForm_zero]
  · intro p q
    apply hin
    rw [r.unitForm_add, h, h, h, Label.add_pat, witnessLine_add]
  · intro p q
    rw [← hc.le_unit, h, h, le_witness_iff]
  · intro p
    rw [← deg_witnessLine d, ← h, TMap.unitForm, Form.deg_reframe,
      AddMap.form, Bundle.deg_form]
    exact (r.deg_eq _).symm
  · intro p q
    apply lub_pair hc.le_unit
    rw [h,h,h]
    exact lub_witness ..
  · intro p q
    apply glb_pair hc.le_unit
    rw [h,h,h]
    exact glb_witness ..
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
