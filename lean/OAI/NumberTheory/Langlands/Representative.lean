module

public import OAI.NumberTheory.Langlands.Param.Semisimple
import OAI.NumberTheory.Langlands.FRep.Char

/-!
# Isomorphism of semisimple representatives
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]
  {X Y Z : FRep ℂ G}

namespace Param

variable (P Q : Param G)

theorem rep_injective : Function.Injective (rep (G := G)) := by
  intro P Q h
  exact ext (by rw [← char_rep, ← char_rep, h])

/-- Identify the semisimple representative via characters. -/
theorem rep_iso (hs : X.Semisimple) (hc : P.char = X.char) : P.rep.Iso X :=
  (P.semisimple_rep.iso_iff_char_eq hs).mpr (P.char_rep.trans hc)

@[simp] theorem iso_rep_iff : P.rep.Iso Q.rep ↔ P = Q := by
  rw [P.semisimple_rep.iso_iff_char_eq Q.semisimple_rep, char_rep, char_rep,
    char_injective.eq_iff]

theorem simple_iff_of_char (hc : P.char = X.char) : P.Simple ↔ X.Simple := by
  constructor
  · intro hs
    exact ((FRep.Simple.iso_iff_char_eq hs).mpr (P.char_rep.trans hc)).simple.mp hs
  · intro hs
    exact (P.rep_iso hs.semisimple hc).simple.mpr hs

theorem rep_zero : (0 : Param G).rep.Iso 0 :=
  rep_iso _ FRep.semisimple_zero FRep.char_zero.symm

theorem rep_one : (1 : Param G).rep.Iso 1 :=
  rep_iso _ FRep.semisimple_one FRep.char_one.symm

theorem rep_add : (P + Q).rep.Iso (P.rep.prod Q.rep) :=
  rep_iso _ (P.semisimple_rep.prod Q.semisimple_rep) (by simp)

theorem rep_mul_of_semisimple (hs : (P.rep.tensor Q.rep).Semisimple) :
    (P * Q).rep.Iso (P.rep.tensor Q.rep) :=
  rep_iso _ hs (by simp)

theorem rep_dual [ContinuousInv G] : P.dual.rep.Iso P.rep.dual :=
  rep_iso _ P.semisimple_rep.dual (by funext; simp)

theorem rep_line (χ : G →ₜ* ℂ) : (line χ).rep.Iso (FRep.line χ.toMonoidHom) :=
  rep_iso _ (FRep.semisimple_line _) (funext fun g => (FRep.char_line _ g).symm)

end Param

namespace FRep

theorem SES.toParam (h : X.SES Y Z) (hx : X.IsContinuous) (hy : Y.IsContinuous)
    (hz : Z.IsContinuous) : Y.toParam hy = X.toParam hx + Z.toParam hz :=
  Param.ext h.char

theorem Semisimple.toParam_inj (hs : X.Semisimple) (ht : Y.Semisimple)
    {hx : X.IsContinuous} {hy : Y.IsContinuous} :
    X.toParam hx = Y.toParam hy ↔ X.Iso Y := by
  rw [← Param.char_injective.eq_iff, hs.iso_iff_char_eq ht]
  rfl

theorem Semisimple.rep_toParam (hs : X.Semisimple) (hx : X.IsContinuous) :
    (X.toParam hx).rep.Iso X :=
  Param.rep_iso _ hs rfl

@[simp] theorem simple_toParam (hx : X.IsContinuous) : (X.toParam hx).Simple ↔ X.Simple :=
  Param.simple_iff_of_char _ rfl

end FRep
end OAI.NumberTheory.Langlands
