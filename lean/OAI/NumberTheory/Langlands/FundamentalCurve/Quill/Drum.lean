module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Pigment.Rolling.Winding
import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Stroke.Hue
import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Curl
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Rolling a supplied pigment -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open CategoryTheory.Langlands

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C] {q : Quill R C}
  {E : Ac.{0}} [Tensor E] {i : TFun C E} {a b : q.D} {X Y : C}
variable [Abel C] [Abel E] {p : q.Ink} {s : q.Pigment i} (v : Stroke p s)
  {ρ : ℝ}

open Filter Topology

variable [TensorExact C]

namespace Stroke

theorem band (h : p.Rolling) (a : q.D) (X : C) :
    v.give (a ⊗ₒ q.J X) ≫ₐ s.back _ =
    i.map (h.turn a X).hom ≫ₐ (i.mul _ X).inv ≫ₐ (v.give a ▷ₐ i X) ≫ₐ s.wide a X := by
  erw [← v.wash_back,← h.turn_wide,i.map_seq,Mor.seq_assoc,← v.wash_wide]
  simp
  rfl

theorem commute [TensorExact E] (h : p.Rolling) (k : s.Rolling) (a : q.D) (X : C) :
    v.give (a ⊗ₒ q.J X) ≫ₐ (k.turn a X).hom =
    i.map (h.turn a X).hom ≫ₐ (i.mul _ X).inv ≫ₐ v.give a ▷ₐ i X := by
  apply (s.wide_mono ..).cancel.mp
  rw [Mor.seq_assoc,k.turn_wide,v.band h]
  simp only [Mor.seq_assoc]

theorem rim (h : p.Rolling) (a : q.D) (X : C) :
    (v.give (a ⊗ₒ q.J X) ≫ₐ s.back _).range =
      (v.give a ▷ₐ i X ≫ₐ s.wide a X).range := by
  rw [v.band h]
  erw [(i.iso (h.turn a X)).hom_epic.range_seq,(i.mul ..).inv_epic.range_seq]

end Stroke

variable [Measured C] [Measured E]

omit [Tensor E] in
private theorem fills {A B : E} {Z : ℕ → E} (g : ∀ n, Mor (Z n) A)
    (full : Tendsto (fun n => (len E).rk (g n)) atTop (𝓝 (len E A)))
    {f : Mor A B} {U : Sb B} (le : ∀ n, (g n ≫ₐ f).range ≤ U) :
    f.range ≤ U := by
  rw [← Sb.ker_proj U, Mor.range_le_ker_iff,
    ← (len_faithful E).rk_eq_zero]
  refine le_antisymm (nonpos_of_add_le_right (a := len E A) ?_) ((len E).rk_nonneg _)
  exact le_of_tendsto' (full.add_const _) fun n =>
    (len E).rk_add_le_of_seq_zero (by
      rw [← Mor.seq_assoc,← Mor.range_le_ker_iff,Sb.ker_proj]
      exact le n)

omit [TensorExact C] in
theorem Well.rolling (w : Well q ρ) (n) : (w.ink n).Rolling :=
  mixed_rolling (w.mixed n)

theorem Supply.rolling [TensorMeasured E] (d : Supply s ρ) : s.Rolling := by
  intro a X
  apply le_antisymm
  · refine fills _ (d.full _) fun n => ?_
    rw [(d.stroke n).rim (d.well.rolling n)]
    exact Mor.range_seq_le ..
  · refine fills (fun n => (d.stroke n).give a ▷ₐ i X) ?_ fun n => ?_
    · simpa only [rk_tensor_map, Length.rk_aid,TensorMeasured.len_tObj] using
        (d.full a).mul_const (len E (i X))
    rw [← (d.stroke n).rim (d.well.rolling n)]
    exact Mor.range_seq_le ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
