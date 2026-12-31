module

public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.EquivBasic
import OAI.NumberTheory.Langlands.DenseTI

/-!
# Comparing wire squares

Squares agreeing on cuts are isomorphic, if source is a model (or
more precisely, the wire functor is subquotient-dense).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSquare

open scoped Ac

universe u

variable {N M A : Ac.{u}} [Tensor N]
  [Abel M] [Tensor M] [Measured M]
  [Abel A] [Tensor A] [Measured A]
  {m : TFun N M} {a : TFun N A}

/-- Iso commuting with the wire comparisons. -/
def Agrees (s t : WireSquare m a) (i : TI s.emb t.emb) : Prop :=
  ∀ X, (i.app (m X)).hom ≫ₐ (t.iso.app X).hom = (s.iso.app X).hom

variable [TensorMeasured M] [TensorMeasured A]
  {s t : WireSquare m a}

theorem exists_ti (d : m.SubquotDense) (h : s.cut = t.cut) :
    ∃ i, s.Agrees t i := by
  obtain ⟨i,hi⟩ := d.exists_ti s.scales.exact t.scales.exact
    (s.iso.trans t.iso.symm) (by
      intro X p
      change ((s.iso.app X).hom ≫ₐ (t.iso.app X).inv).push (s.emb.sub p) = _
      rw [Mor.seq_push, ← cut_apply, h, cut_apply, ← Mor.seq_push]
      simp)
  exact ⟨i, fun X => by
    rw [hi]
    change ((s.iso.app X).hom ≫ₐ (t.iso.app X).inv) ≫ₐ _ = _
    simp⟩

theorem isEquiv [HasWireExtensions.{u}] (d : m.SubquotDense) (e : a.SubquotDense)
    (h : s.cut.Surjective) : s.emb.IsEquiv := by
  obtain ⟨t,ht⟩ := exists_cut e (s.cut.inv h)
  obtain ⟨i,_⟩ := exists_ti d (s := .refl m) (t := s.seq t) (by simp [ht])
  obtain ⟨j,_⟩ := exists_ti e (s := t.seq s) (t := .refl a) (by simp [ht])
  exact AF.IsEquiv.of_inverse (G := t.emb.toAF) i.toAI j.toAI

end OAI.NumberTheory.Langlands.WireSquare
