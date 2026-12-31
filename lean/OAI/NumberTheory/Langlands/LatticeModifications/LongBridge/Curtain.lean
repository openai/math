module

public import OAI.NumberTheory.Langlands.AssemblyDefs
public import OAI.NumberTheory.Langlands.AF.ScalesBasic

import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-! Reflecting Assembly through a length-preserving exact functor. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
variable {A : Type*} [GeneralizedBooleanAlgebra A] {Ω : A} {ν : A → ℝ}

/-- Reflect assembly when the piece cuts and legs are identified upstairs. -/
lemma reflectAssembly
    {F : AF C D} (s : F.Scales 1)
    {V X : C} {K : A → Sb V} {b : A → Mor V X}
    {V' X' : D} {K' : A → Sb V'} {b' : A → Mor V' X'}
    (u : IsoA V' (F V)) (v : IsoA X' (F X))
    (sq : ∀ a, b' a ≫ₐ v.hom = u.hom ≫ₐ F.map (b a))
    (cut : ∀ a, u.hom.push (K' a) = F.sub (K a))
    (h : Assembly Ω K' ν b') :
    Assembly Ω K ν b where
  add := by
    constructor
    · apply s.faithful_one
      rw [F.map_zero, ← u.hom_isIso.epic.cancel, ← sq, h.add.bot, Mor.zero_seq, Mor.seq_zero]
    · intro a c e
      apply s.faithful_one
      rw [F.map_add, ← u.hom_isIso.epic.cancel, Mor.seq_add, ← sq, ← sq, ← sq,
        h.add.add e, Mor.add_seq]
  supp a := by
    apply s.faithful_one
    rw [← u.hom_isIso.epic.cancel, ← sq, ← sq, h.supp]
  kill a := by
    apply s.faithful_one.sub_le_sub.mp
    rw [s.exact.sub_ker, ← cut, Mor.push_le_iff, ← Mor.ker_seq, ← sq]
    exact (h.kill _).trans (by rw [Mor.ker_seq]; exact Mor.ker_le_pull ..)
  anti _ _ le := by
    apply s.faithful_one.sub_le_sub.mp
    rw [← cut, ← cut]
    exact u.hom.push_mono (h.anti le)
  mass := h.mass
  attains := by rw [← s.len_eq, ← (len _).iso v, h.attains]
  bound a := by
    have l := (len _).sb_add_quot (K a)
    have m := (len _).sb_add_quot (K' a)
    rw [← s.sb_eq, ← cut, (len _).sb_push_monic u.hom_isIso.monic,
      ← s.len_eq V, ← (len _).iso u] at l
    exact le_trans (le_of_eq (add_left_cancel (l.trans m.symm))) (h.bound a)
  generates S all := by
    have t : v.hom.pull (F.sub S) = ⊤ := by
      refine h.generates _ fun a => ?_
      rw [← Mor.push_le_iff, ← Mor.range_seq, sq]
      refine le_trans ?_ (F.sub_mono (all a))
      rw [s.exact.sub_range, Mor.range_seq]
      exact Mor.push_le_range ..
    apply s.faithful_one.sub_injective
    apply v.hom_isIso.epic.pull_injective
    rw [t, F.sub_top, Mor.pull_top]

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
