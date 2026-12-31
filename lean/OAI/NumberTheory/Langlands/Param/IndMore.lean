module

public import OAI.NumberTheory.Langlands.ParamInd
public import OAI.NumberTheory.Langlands.ParamRoots
public import OAI.NumberTheory.Langlands.Param.Factors
public import OAI.GroupTheory.Langlands.WeilTransfer
import OAI.NumberTheory.Langlands.InductionDeterminant
import OAI.NumberTheory.Langlands.FRep.Semisimple
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.FactorRep
import OAI.NumberTheory.Langlands.FRep.Frobenius

/-!
# Frobenius reciprocity and induced determinants
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open GroupTheory.Langlands

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [SeparatelyContinuousMul G]
  (P : Param H) (Q : Param G) (f : H →ₜ* G)

theorem ind_monotone : Monotone (fun P : Param H => P.ind f) := by
  rintro X Y ⟨Z, rfl⟩
  exact ⟨_, ind_add ..⟩

variable {f} (hf : GoodInd f)
include hf

theorem rep_ind [f.toMonoidHom.range.FiniteIndex] :
    (P.ind f).rep.Iso (P.rep.ind f.toMonoidHom) :=
  rep_iso _ (P.semisimple_rep.ind _) (P.char_ind_rep hf)

/-- Frobenius reciprocity. -/
theorem homDim_ind : Q.homDim (P.ind f) = (Q.comp f).homDim P := by
  let := hf.finiteIndex
  unfold homDim
  rw [(FRep.Iso.refl _).homDim (P.rep_ind hf),
    (Q.rep_comp_of_finiteIndex f).homDim (.refl _), FRep.homDim_ind]

theorem homDim_ind_left : (P.ind f).homDim Q = P.homDim (Q.comp f) := by
  rw [homDim_comm, P.homDim_ind Q hf, homDim_comm]

theorem le_ind_comp : Q ≤ (Q.comp f).ind f := by
  rw [le_iff_homDim]
  intro A _
  rw [homDim_ind _ _ hf]
  exact A.homDim_le_comp Q f

theorem le_comp_ind : P ≤ (P.ind f).comp f := by
  let := hf.finiteIndex
  rw [← embeds_rep_iff]
  have e := ((P.ind f).rep_comp_of_finiteIndex f).trans ((P.rep_ind hf).comp f.toMonoidHom)
  exact (P.rep.embeds_ind_comp hf.injective).trans e.symm.embeds

theorem Simple.ind_iff {P : Param H} {Q : Param G} (hp : P.Simple) (hq : Q.Simple) :
    Q ≤ P.ind f ↔ P ≤ Q.comp f := by
  rw [hq.le_iff, hp.le_iff, homDim_ind _ _ hf, homDim_comm]

theorem exists_simple_over {P : Param H} (hp : P.Simple) :
    ∃ A : Param G, A.Simple ∧ P ≤ A.comp f := by
  obtain ⟨A, hle, ha⟩ := exists_simple_le (mt (P.ind_eq_zero hf).mp hp.ne_zero)
  exact ⟨A, ha, (hp.ind_iff hf ha).mp hle⟩

theorem det_ind (g : G) :
    (P.ind f).det g = ((1 : Param H).ind f).det g ^ P.dim *
      (ver f.toMonoidHom P.detUnit.toMonoidHom g : ℂ) := by
  let := hf.finiteIndex
  rw [(P.ind f).det_of_char _ (P.char_ind_rep hf), FRep.det_ind _ hf.injective,
    ((1 : Param H).ind f).det_of_char _
      (char_ind_of_char _ hf 1 FRep.char_one.symm)]
  rfl

theorem det_ind_lineUnit (χ : H →ₜ* ℂˣ) (g : G) :
    ((lineUnit χ).ind f).det g = ((1 : Param H).ind f).det g *
      (ver f.toMonoidHom χ.toMonoidHom g : ℂ) := by
  rw [det_ind _ hf, detUnit_lineUnit, dim_lineUnit, pow_one]

end OAI.NumberTheory.Langlands.Param
