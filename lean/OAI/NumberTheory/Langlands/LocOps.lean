module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.Frob
public import OAI.NumberTheory.Langlands.ParamRoots
public import OAI.NumberTheory.Langlands.LocalWeil.ArchTime
public import OAI.NumberTheory.Langlands.FiniteTime

import OAI.NumberTheory.Langlands.FinPlace.Residue

/-! Operations with localizations. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands

open HasTime GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasLoc K]

namespace GlobalLanglandsGroup

variable [LocCompatible K]

lemma time_locFin (v : FinPlace F) (x) : time (locFin K ι v x) = time x := by
  change (locFin K ι v x).fst.toAdd = _
  rw [LocCompatible.time_fin]
  exact LocalWeil.ntime_apply_na x.1

lemma time_locInf (v : InfinitePlace F) (x) : time (locInf K ι v x) = time x :=
  congrArg Multiplicative.toAdd (LocCompatible.time_inf ι v x)

lemma time_aFrob (v : FinPlace F) : time (aFrob K ι v) = Real.log v.q := by
  rw [aFrob, time_locFin]
  change time (WeilDegree.frob (LocalWeil v.Comp)) = _
  rw [WeilDegree.time_eq, LocalWeil.q_eq, FinPlace.resCard_comp]
  simp

lemma time_gFrob (v : FinPlace F) : time (gFrob K ι v) = -Real.log v.q := by
  rw [gFrob, time_inv, time_aFrob]

end GlobalLanglandsGroup

namespace Param

open Extensions

variable {K ι} (P Q : Param (ZF K ι))

-- Localization uses reducible abbreviations, so all the basic `Param.comp`
-- simplification lemmas apply.

lemma locFin_twist [LocCompatible K] (v : FinPlace F) (s : ℂ) :
    (P.twist s).locFin v = (P.locFin v).twist s :=
  P.comp_twist _ _ (time_locFin K ι v)

lemma locInf_twist [LocCompatible K] (v : InfinitePlace F) (s : ℂ) :
    (P.twist s).locInf v = (P.locInf v).twist s :=
  P.comp_twist _ _ (time_locInf K ι v)

variable (v : FinPlace F)

lemma gFrobRoots_eq :
    P.gFrobRoots v = (P.locFin v).roots ((WeilDegree.frob _)⁻¹, 1) := by
  rw [gFrobRoots, gFrob_eq, roots_comp]

@[simp] lemma zero_notMem_gFrobRoots : 0 ∉ P.gFrobRoots v := P.zero_notMem_roots _

@[simp] lemma card_gFrobRoots : (P.gFrobRoots v).card = P.dim := P.card_roots _

@[simp] lemma sum_gFrobRoots : (P.gFrobRoots v).sum = P.char (gFrob K ι v) := P.sum_roots _

@[simp] lemma prod_gFrobRoots : (P.gFrobRoots v).prod = P.det (gFrob K ι v) := P.prod_roots _

@[simp] lemma gFrobRoots_zero : (0 : Param (ZF K ι)).gFrobRoots v = 0 := roots_zero _

@[simp] lemma gFrobRoots_one : (1 : Param (ZF K ι)).gFrobRoots v = {1} := roots_one _

@[simp] lemma gFrobRoots_add :
    (P + Q).gFrobRoots v = P.gFrobRoots v + Q.gFrobRoots v := roots_add ..

lemma gFrobRoots_mul :
    (P * Q).gFrobRoots v = (P.gFrobRoots v).tensor (Q.gFrobRoots v) := roots_mul ..

lemma gFrobRoots_dual : P.dual.gFrobRoots v = (P.gFrobRoots v).map (·⁻¹) := roots_dual ..

lemma gFrobRoots_twist [LocCompatible K] (s : ℂ) :
    (P.twist s).gFrobRoots v =
    (P.gFrobRoots v).map (Complex.exp (s * (↑(-Real.log v.q) : ℂ)) * ·) := by
  rw [gFrobRoots, gFrobRoots, roots_twist, time_gFrob]

@[simp] lemma gFrobRoots_line (χ : ZF K ι →ₜ* ℂ) :
    (line χ).gFrobRoots v = {χ (gFrob K ι v)} := roots_line ..

@[simp] lemma gFrobRoots_lineUnit (χ : ZF K ι →ₜ* ℂˣ) :
    (lineUnit χ).gFrobRoots v = {(χ (gFrob K ι v) : ℂ)} := roots_lineUnit ..

@[simp] lemma gFrobRoots_sum {J : Type*} (p : J → Param (ZF K ι)) (s : Finset J) :
    (∑ j ∈ s, p j).gFrobRoots v = ∑ j ∈ s, (p j).gFrobRoots v := roots_sum ..

@[simp] lemma gFrobRoots_multiset_sum (s : Multiset (Param (ZF K ι))) :
    s.sum.gFrobRoots v = (s.map (·.gFrobRoots v)).sum := roots_multiset_sum ..

end Param
end OAI.NumberTheory.Langlands
