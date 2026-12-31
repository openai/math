module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import OAI.NumberTheory.Langlands.Param.FiniteArtinDefs
import OAI.NumberTheory.Langlands.Param.Artin
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.ParamRestriction
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Matching finite-place Euler roots and conductor to P2 definitions
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Param

open WeilDegree UpperRam MeasureTheory

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W]
  (P : Param (W × SU2))

theorem fixedDim_weilPart_ram (r : ℝ) :
    P.weilPart.fixedDim (ram r) =
      (P.comp (.inl W SU2)).fixedDim (ram r) := by
  rw [fixedDim_eq_homDim, fixedDim_eq_homDim]
  congr 1
  ext g
  simpa [char_comp] using P.char_weilPart_on_inertia (ram_le _ _ g.2)


/-- P2 conductor, with P corresponding to X (so arithmetic
Euler roots are computed in Lean by applying eulerRoots to P.dual).
Integral is in the full space of X; `comp (.inl..)` means restrict
from W × SU2 to W. -/
theorem artin_dual_formula :
    let f := fun r => (P.dim : ℝ) - (P.comp (.inl W SU2)).fixedDim (ram r)
    IntegrableOn f (Set.Ioi (0:ℝ)) ∧
    P.dual.artin = P.dim - (P.dual.eulerRoots.card : ℝ) + ∫ r in Set.Ioi (0:ℝ), f r := by
  dsimp
  have he : P.weilPart.rep.ramCodim =
      fun r => (P.dim : ℝ) - (P.comp (.inl W SU2)).fixedDim (ram r) := by
    funext r
    rw [FRep.ramCodim, ← fixedDim_weilPart_ram, dim_rep, dim_weilPart]
    rfl
  rw [← he]
  refine ⟨P.weilPart.ramFinite_rep.integrable, ?_⟩
  rw [artin_dual, card_eulerRoots_dual, card_eulerRoots]
  rfl

omit [UpperRam W]

/-- P2 Euler roots formula for any decomposition, and
existence of such a decomposition, all as parameters (semisimple,
which suffices as the application is unitary). -/
theorem eulerRoots_dual_formula (g : W) (hg : deg g = 1) :
    let Valid := fun s : Multiset (Param W × ℕ) => P = (s.map (fun b => b.1.sp b.2)).sum
    (∃ s, Valid s) ∧
    ∀ s, Valid s → P.dual.eulerRoots =
      (s.map fun b => ((b.1.fixed (inertia W)).roots g).map
        ((q W : ℂ)^(-(b.2 : ℂ)/2) * ·)).sum := by
  refine ⟨⟨P.spFactors, P.sum_spFactors.symm⟩, fun s e => ?_⟩
  change P = _ at e
  rw [e, dual_multiset_sum, eulerRoots_multiset_sum, Multiset.map_map, Multiset.map_map]
  refine congrArg (fun f => (Multiset.map f s).sum) ?_
  funext b
  simp only [Function.comp_apply]
  rw [dual_sp, eulerRoots_sp, fixed_dual, roots_dual_eq, inv_inv]
  congr 1
  exact (trivialOn_fixed _ _).roots_eq_of_degree (by simp [hg])

end OAI.NumberTheory.Langlands.Param
