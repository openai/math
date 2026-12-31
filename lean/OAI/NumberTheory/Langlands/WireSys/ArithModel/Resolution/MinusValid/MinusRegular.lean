module

public import OAI.NumberTheory.Langlands.ResolutionMinus
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.Realizes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongAt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DenseBundles

/-!
# Regularity of the minus variant

Coherence always under regularity; strength has to be tested.
It suffices to test on (arbitrary) subbundles of wires; or more
generally a family such that every bundle is presented as an
interval in one from the family.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.MinusValid

open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
    {M : S.ArithModel} {H : M.Resolution} {J : Set M.R.UnitForm}
    (v : H.MinusValid J)

include v

theorem toRealizes : H.Realizes :=
  ⟨v.full, v.generates.generic, v.realize_cut, v.cutExact⟩

theorem presentation (A : H.R.Bundle) :
    ∃ (X : C) (B : H.R.Bundle) (i : Mor B.obj (H.bundle X).obj) (p : Mor B.obj A.obj),
      i.Monic ∧ p.Epic := by
  obtain ⟨X,Y,i,p,hi,hp⟩ := v.generates.coherent A.obj
  have : IsBundle ((H.F.toAF.seq H.R.obj) X) := inferInstanceAs (IsBundle (H.bundle X).obj)
  exact ⟨X, ⟨Y,_,IsoA.refl _, IsBundle.of_monic hi⟩, i, p, hi, hp⟩

theorem coherent (h : M.Regular) : H.R.Coherent := by
  let := h.complete
  let := h.coherent
  exact v.toRealizes.coherent

theorem isDense (h : M.Regular) : H.R.IsDense where
  dense A := by
    obtain ⟨X,B,i,p,hi,hp⟩ := v.presentation A
    exact Bundle.dense_of_epic (B := B) (Bundle.dense_of_monic (v.toRealizes.dense h X) hi) hp


theorem strong_iff (h : M.Regular) :
    H.realize.Strong ↔
      ∀ (X : C) (B : H.R.Bundle) (i : Mor B.obj (H.bundle X).obj),
        i.Monic → H.realize.KeepsAt B := by
  let := h.coherent
  let := v.coherent h
  rw [Map.strong_iff_strongAt]
  refine ⟨fun hh _ B _ _ => (hh B).keepsAt v.cutExact, fun hk A => ?_⟩
  obtain ⟨X,B,i,p,hi,hp⟩ := v.presentation A
  exact ((hk X B i hi).epic hp).strongAt v.cutExact

end OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.MinusValid
