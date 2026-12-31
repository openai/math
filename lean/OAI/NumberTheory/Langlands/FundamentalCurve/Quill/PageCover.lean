module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Page
public import OAI.NumberTheory.Langlands.PointInterval
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.SplitExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-! # Presentation by pages -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open ArithmeticIntersections Arith bip
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C] (q : Quill R C)

theorem satMono_graph {X Y Z : R.C} [IsBundle Z] {i : Mor X Y}
    (hi : i.SatMono) (f : Mor X Z) : (lift i f).SatMono := by
  have h : ShortExactA (lift (aid X) f) (desc (-f) (aid Z)) := by
    refine .of_split (by simp [lift_desc]) inr (by simp) fst (by simp) ?_
    apply bip.ext_out
    · apply bip.ext_in <;> simp [Mor.add_seq, Mor.seq_add]
    · simp [Mor.seq_add]
  have : lift i f = lift (aid X) f ≫ₐ bip.map i (aid Z) := by
    apply bip.ext_in <;> simp
  rw [this]
  exact h.satMono.seq (satMono_map hi (IsoA.refl _).hom_isIso.satMono)

theorem encode (a b : q.D) (g : Mor (q.U a) (q.U b)) :
    ∃ (c : q.D) (f : Mor c b), (q.U.map f).range = g.range := by
  let c := q.spell _ _ (lift (q.i a) (g ≫ₐ q.i b) ≫ₐ (q.F.bipIso ..).inv)
    ((satMono_graph (q.ok a) _).seq (q.F.bipIso ..).inv_isIso.satMono)
  refine ⟨c, q.arr snd g ?_, rfl⟩

  change g ≫ₐ q.i b =
    (lift (q.i a) (g ≫ₐ q.i b) ≫ₐ (q.F.bipIso ..).inv) ≫ₐ q.F.map snd
  simp

def Printed : Prop :=
  ∀ M, ∃ (a b : q.D) (f : Mor a b) (p : Mor (q.U b) M), ExactA (q.U.map f) p ∧ p.Epic

theorem printed_of_cover (h : ∀ M, ∃ (a : q.D) (p : Mor (q.U a) M), p.Epic) : q.Printed := by
  intro M
  obtain ⟨b, p, hp⟩ := h M
  obtain ⟨a, g, hg⟩ := h p.ker.obj
  obtain ⟨c, f, hf⟩ := q.encode a b (g ≫ₐ p.ker.incl)
  refine ⟨c, b, f, p, ?_, hp⟩
  rw [ExactA.iff_range, hf, hg.range_seq]
  simp

abbrev over (F : TFun C R.B) : Quill R C where
  F := F.seq R.objT
  ink X := (F.bundle X).isBundle

theorem printed_over [IntervalAPI] {F : TFun C R.B} (h : F.FormGenerates false) :
    (over F).Printed := by
  apply printed_of_cover
  intro M
  obtain ⟨B, p, hb, hp⟩ := R.cover' M
  have : IsBundle B := ⟨hb⟩
  obtain ⟨X, _, _, _, _, i, _, g, hs, hg⟩ := h.interval_bundle B
  exact ⟨(over F).spell X _ i hs.satMono, g ≫ₐ p, hg.seq hp⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
