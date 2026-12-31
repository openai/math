module

public import OAI.NumberTheory.Langlands.LabelRows
public import OAI.NumberTheory.Langlands.LMSMixed
public import OAI.NumberTheory.Langlands.LabelCat.LabelIncl

/-!
# Instance transfers to the labelled category
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

private theorem transportNum {C D : Ac} {X : C} {n : ℕ} (h : (n • aid X).IsIso)
    (F : AF C D) {Y : D} (e : IsoA (F X) Y) : (n • aid Y).IsIso := by
  have hf : F.map (n • aid X) = n • aid (F X) := calc
    _ = n • F.map (aid X) := map_nsmul (F.mapHom _ _) n _
    _ = _ := by rw [F.map_aid]
  suffices F.map (n • aid X) ≫ₐ e.hom = e.hom ≫ₐ (n • aid Y) from
    Mor.IsIso.of_seq_right (this ▸ (F.map_isIso h).seq e.hom_isIso) e.hom_isIso
  rw [hf]
  calc
    _ = n • (aid (F X) ≫ₐ e.hom) := map_nsmul (Mor.postHom e.hom) n _
    _ = n • (e.hom ≫ₐ aid Y) := by rw [Mor.aid_seq, Mor.seq_aid]
    _ = _ := (map_nsmul (Mor.preHom e.hom) n _).symm

/-- A tensor functor sends ℚ-linearity to ℚ-linearity. -/
theorem QLinear.of_tFun {C D : Ac} [Tensor C] [Tensor D] [QLinear C] (F : TFun C D) :
    QLinear D where
  isIso_nsmul_aid X n hn := transportNum
    (transportNum (QLinear.isIso_nsmul_aid (tUnit C) n hn) F.toAF F.unit.symm)
    (tRight X) (tLUnit X)


namespace Rows.Spans

variable {C D : Ac} [Tensor C] [Tensor D] [Rows C] [Rows D]

theorem push_obj {X : C} (hX : Spans X) (F : AF C D) (h : ∀ A : Row C, Spans (F A.obj)) :
    Spans (F X) := by
  induction hX with
  | zero h => exact .zero (F.map_isZero h)
  | row A => exact h A
  | bip _ _ a b => exact (a.bip b).iso (F.bipIso ..).symm
  | iso _ e a => exact a.iso (F.iso e)

theorem tensor_obj {X Y : C} (hX : Spans X) (hY : Spans Y) : Spans (X ⊗ₒ Y) :=
  hX.push_obj (tRight Y) fun A => hY.push_obj (tLeft A.obj) fun B => .row (A * B)

end Rows.Spans

namespace LabelCat

variable {C : Ac} [Tensor C] {G : SG} (L : LabelCat C G) [L.Law]

instance [QLinear C] : QLinear L.cat := QLinear.of_tFun L.incl

@[instance_reducible] def atomAF (s : G) : AF C L.cat where
  obj X := L.atom X s
  map f := L.single (L.pure_atom _ s) (L.pure_atom _ s) (.id s) f
  map_add _ _ := map_add _ _ _
  map_aid _ := (L.aid_eq (L.pure_atom _ s)).symm
  map_seq _ _ := by rw [L.single_seq]; exact L.single_congr (GA.id_seq (.id s)).symm rfl

variable [Rows C]

instance [Rows.Mixable C] : Rows.Mixable L.cat where
  span X := by
    obtain ⟨_, _, e⟩ := X
    induction e with
    | zero => exact .zero (.zero L.cat)
    | one => exact .row 1
    | atom X s =>
      exact (Rows.Mixable.span X).push_obj (L.atomAF s) fun A => .row (L.rMk A s)
    | sum _ _ a b => exact a.bip b
    | mul _ _ a b => exact a.tensor_obj b
  orthog {A B} h f := by
    induction f using L.mor_induction A.pure B.pure with
    | zero => rfl
    | add _ _ a b => rw [a, b, zero_add]
    | single g f =>
      have n : ¬ A.lBase.Same B.lBase := fun p => h (Row.label_same_iff.mpr ⟨p, g.cl_eq⟩)
      rw [Rows.Mixable.orthog n f, map_zero]

instance [IsLeftCancelMul (Rows.Grade C)] [IsLeftCancelMul G.Pi0] :
    IsLeftCancelMul (Rows.Grade L.cat) where
  mul_left_cancel A _ _ h := Prod.ext
    (mul_left_cancel (a := A.1) (congrArg (·.1) h))
    (congrArg ULift.up (mul_left_cancel (a := A.2.down) (congrArg (·.2.down) h)))

end LabelCat
end OAI.NumberTheory.Langlands
