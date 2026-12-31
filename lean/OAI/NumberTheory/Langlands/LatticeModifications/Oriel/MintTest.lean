module

public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.AFExact

/-! # A mint reflection trick -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open CategoryTheory
open scoped Ac

variable {H : Heart} {Y : Mint H} {r : ℝ} (y : Y.Good r)

include y


lemma mint_len {X Z} (i : Y.up.obj X ≅ Y.up.obj Z) : len H.C X = len H.C Z :=
  mul_left_cancel₀ y.pos.ne'
    ((y.mass X).symm.trans ((Y.metal.price.mass_iso i).trans (y.mass Z)))

lemma mint_faith : Y.lift.Faithful := by
  refine y.exact.faithful_iff.mpr fun X h => len_faithful H.C X ?_
  exact (mint_len y (X := X) (Z := 0)
    ((h.isoZero.trans Y.lift.zeroIso.symm).unheart)).trans (len H.C).zero

lemma mint_iso {X Z} {f : Mor X Z} (h : IsIso (Y.up.map f)) : f.IsIso :=
  (mint_faith y).of_map_isIso (IsoA.heart (@asIso _ _ _ _ (Y.up.map f) h)).hom_isIso


lemma mint_monic_iso {X Z} {f : Mor X Z} (h : f.Monic) (i : Y.up.obj X ≅ Y.up.obj Z) :
    f.IsIso := by
  have e := (len_faithful H.C).monic_iff.mp h
  exact (len_faithful H.C).isIso_iff.mpr ⟨e,e.trans (mint_len y i)⟩

lemma mint_rectangle {X Z A B} {a : Mor X A} {b : Mor Z B}
    {f : Mor X Z} {g : Mor A B}
    (ma : a.Monic)
    (sq : f ≫ₐ b = a ≫ₐ g) (h : IsIso (Y.up.map g))
    (i : Y.up.obj X ≅ Y.up.obj Z) : f.IsIso :=
  mint_monic_iso y (sq.symm ▸ ma.seq (mint_iso y h).monic : (f ≫ₐ b).Monic).of_seq i

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
