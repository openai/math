module
public import OAI.Yamabe.Monopole.GaugeCoverTopology
public import OAI.Yamabe.Manifolds.SmoothGroupHom.LieCover
public import OAI.Yamabe.Monopole.GaugeSmooth
public import OAI.Yamabe.Manifolds.Lie.OneParameter
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OAI

/-!
Lie group structure on the universal covering group of the gauge group.
-/

@[expose] public noncomputable section

namespace Yamabe.Monopole

open Manifolds Filter Topology
open scoped Real

namespace UniversalGaugeCover

instance : Space UniversalGaugeCover := (inferInstance : Space ((Fin 3 → Sp1) × ℝ))
instance : Unparameterized UniversalGaugeCover :=
    (inferInstance : Unparameterized ((Fin 3 → Sp1) × ℝ))

variable {X : Type*} [TopologicalSpace X] [Space X]
  {n : ℕ∞} {s : Set X} {x : X} {f : X → UniversalGaugeCover}

theorem sw_iff :
    SmoothWithin n f s x ↔ (∀ i, SmoothWithin n (fun y => pr i (f y)) s x) ∧ SmoothWithin n (fun y => last (f y)) s x := by
  change SmoothWithin n (fun y => (fun i => pr i (f y), last (f y))) s x ↔ _
  constructor
  · exact fun h => ⟨h.fst.apply, h.snd⟩
  · rintro ⟨h, h'⟩
    have hg : SmoothWithin n (fun y => ((fun i => pr i (f y), last (f y))).1) s x := smoothWithin_pi.mpr h
    exact hg.prodMk h'

theorem smooth_iff :
    Smooth n f ↔ (∀ i, Smooth n (fun y => pr i (f y))) ∧ Smooth n (fun y => last (f y)) :=
  ⟨fun h => ⟨fun i x => (sw_iff.mp (h x)).1 i, fun x => (sw_iff.mp (h x)).2⟩,
   fun ⟨h,h'⟩ x => sw_iff.mpr ⟨fun i => h i x, h' x⟩⟩

theorem smooth_pr (i : Fin 3) : Smooth n (pr i) :=
  (smooth_iff.mp (smooth_id (X := UniversalGaugeCover) (n := n))).1 i

theorem smooth_last : Smooth n last :=
  (smooth_iff.mp (smooth_id (X := UniversalGaugeCover) (n := n))).2

@[jet] theorem sw_pr (i : Fin 3) (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => pr i (f y)) s x := (sw_iff.mp hf).1 i

@[jet] theorem sw_last (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => last (f y)) s x := (sw_iff.mp hf).2

@[jet] theorem sw_mk {g : X → Fin 3 → Sp1} {c : X → ℝ}
    (hg : SmoothWithin n g s x) (hc : SmoothWithin n c s x) : SmoothWithin n (fun y => mk (g y) (c y)) s x :=
  sw_iff.mpr ⟨smoothWithin_pi.mp hg, hc⟩

instance : SmoothGroup UniversalGaugeCover where
  smooth_mul := by
    have a : Smooth ⊤ (fun x : ℝ × ℝ => x.1 + x.2) := .of_contDiff (by fun_prop)
    apply smooth_iff.mpr
    simp only [map_mul, last_mul]
    exact ⟨fun i => ((smooth_pr i).comp smooth_fst).gmul ((smooth_pr i).comp smooth_snd),
      a.comp ((smooth_last.comp smooth_fst).prodMk (smooth_last.comp smooth_snd))⟩
  smooth_inv := by
    have a : Smooth ⊤ (fun x : ℝ => -x) := .of_contDiff (by fun_prop)
    exact smooth_iff.mpr ⟨fun i => (smooth_pr i).ginv, a.comp smooth_last⟩

def prG (i : Fin 3) : UniversalGaugeCover →G Sp1 := ⟨pr i, smooth_pr i⟩
@[simp] theorem prG_apply (i : Fin 3) (g : UniversalGaugeCover) : prG i g = pr i g := rfl

@[no_expose] def ex (x : GaugeAlgebra) : UniversalGaugeCover :=
  mk (fun i => Lie.exp Sp1 (GaugeAlgebra.pr i x)) (GaugeAlgebra.last x / (2 * π))

@[no_expose] def lg (g : UniversalGaugeCover) : GaugeAlgebra :=
  GaugeAlgebra.mk (fun i => Lie.log Sp1 (pr i g)) (2 * π * last g)

theorem smooth_ex : Smooth ⊤ ex := by
  have h : Smooth ⊤ (fun x => GaugeAlgebra.last x / (2 * π)) :=
    .of_contDiff (GaugeAlgebra.last.contDiff.div_const _)
  exact smooth_iff.mpr ⟨fun i => (Lie.smooth_exp Sp1).comp (.of_contDiff (GaugeAlgebra.pr i).contDiff), h⟩

theorem sa_lg : SmoothAt ⊤ lg 1 := by
  have h : SmoothAt ⊤ (fun g i => Lie.log Sp1 (pr i g)) 1 := by
    refine smoothAt_pi.mpr fun i => ?_
    exact (Lie.smoothAt_log Sp1).comp_of_eq (smooth_pr i 1) rfl
  have hm : Smooth ⊤ (fun x => 2 * π * x) := .of_contDiff (by fun_prop)
  have h' : SmoothAt ⊤ (fun g => 2 * π * last g) 1 := (hm.comp smooth_last) 1
  exact (Smooth.of_contDiff GaugeAlgebra.equiv.symm.contDiff).comp_smoothAt (h.prodMk h')

theorem lg_ex : ∀ᶠ x in 𝓝 0, lg (ex x) = x := by
  have h : ∀ᶠ x in 𝓝 (0:GaugeAlgebra), ∀ i, Lie.log Sp1 (Lie.exp Sp1 (GaugeAlgebra.pr i x)) = GaugeAlgebra.pr i x :=
    eventually_all.mpr fun i =>
      ((GaugeAlgebra.pr i).continuous.tendsto 0).eventually (Lie.log_exp_ee Sp1)
  refine h.mono fun x hx => GaugeAlgebra.ext_pr hx ?_
  change 2 * π * (GaugeAlgebra.last x / (2 * π)) = _
  field_simp

theorem ex_lg : ∀ᶠ g in 𝓝 1, ex (lg g) = g := by
  have h : ∀ᶠ g in 𝓝 (1:UniversalGaugeCover), ∀ i, Lie.exp Sp1 (Lie.log Sp1 (pr i g)) = pr i g :=
    eventually_all.mpr fun i =>
      ((continuous_pr i).tendsto 1).eventually (Lie.exp_log_ee Sp1)
  refine h.mono fun g hg => ext hg ?_
  change 2 * π * last g / (2 * π) = _
  field_simp

theorem ex_add_smul (r t : ℝ) (x : GaugeAlgebra) :
    ex ((r+t) • x) = ex (r • x) * ex (t • x) := by
  apply ext
  · intro i; exact Lie.exp_add_smul Sp1 r t (GaugeAlgebra.pr i x)
  · simp only [last_mul, ex, last_mk, add_smul, map_add, add_div]

@[reducible] instance : LieGroup UniversalGaugeCover :=
  LieGroup.of {
    toSmoothGroup := inferInstance
    toUnparameterized := inferInstance
    Lie := GaugeAlgebra
    exp := ex
    log := lg
    smooth_exp := smooth_ex
    smoothAt_log := sa_lg
    log_exp_eventually := lg_ex
    exp_log_eventually := ex_lg
    exp_add_smul := ex_add_smul
  }

example : Lie UniversalGaugeCover = GaugeAlgebra := by with_reducible rfl

@[simp] theorem pr_exp (i : Fin 3) (x : GaugeAlgebra) : pr i (Lie.exp UniversalGaugeCover x) = Lie.exp Sp1 (GaugeAlgebra.pr i x) := by rfl
@[simp] theorem last_exp (x : GaugeAlgebra) : last (Lie.exp UniversalGaugeCover x) = GaugeAlgebra.last x / (2 * π) := by rfl

@[simp] theorem pr_log (i : Fin 3) (g : UniversalGaugeCover) :
    GaugeAlgebra.pr i (Lie.log UniversalGaugeCover g) = Lie.log Sp1 (pr i g) := by rfl
@[simp] theorem last_log (g : UniversalGaugeCover) :
    GaugeAlgebra.last (Lie.log UniversalGaugeCover g) = 2 * π * last g := by rfl

def lastG : UniversalGaugeCover →G Multiplicative ℝ where
  toFun g := .ofAdd (last g)
  map_one' := rfl
  map_mul' _ _ := rfl
  smooth' := smooth_ofAdd.comp smooth_last

@[simp] theorem lastG_apply (g : UniversalGaugeCover) :
    lastG g = .ofAdd (last g) := rfl

@[simp] theorem dLie_prG (i : Fin 3) : (prG i).dLie = GaugeAlgebra.pr i :=
  SmoothGroupHom.dLie_unique _ _ (pr_exp i)

theorem dLie_lastG : lastG.dLie = (2 * π)⁻¹ • GaugeAlgebra.last :=
  SmoothGroupHom.dLie_unique _ _ fun x => by
    rw [lastG_apply, last_exp, Lie.exp_multiplicative, div_eq_inv_mul]
    rfl

def toLift : UniversalGaugeCover →G CoveringGaugeGroup := ⟨toLift0, by
  have lin : Smooth ⊤ (fun x => 2 * π * x) := .of_contDiff (by fun_prop)
  exact CoveringGaugeGroup.smooth_iff.mpr ⟨fun i => smooth_pr i, CircleLie.smooth_exp.comp (lin.comp smooth_last)⟩⟩

theorem toLift_apply (g : UniversalGaugeCover) : toLift g = toLift0 g := rfl

theorem toLift_cover : toLift.IsCover :=
  .of_cover toLift0_cover

@[simp] theorem pr_toLift (g : UniversalGaugeCover) (i) : CoveringGaugeGroup.pr i (toLift g) = pr i g := rfl

@[simp] theorem last_toLift (g : UniversalGaugeCover) :
    CoveringGaugeGroup.last (toLift g) = Circle.exp (2 * π * last g) := rfl

theorem toLift_exp (x : GaugeAlgebra) :
    toLift (Lie.exp UniversalGaugeCover x) = Lie.exp CoveringGaugeGroup x := by
  apply CoveringGaugeGroup.ext
  · intro i
    rw [pr_toLift, pr_exp, CoveringGaugeGroup.pr_exp]
  · rw [last_toLift, last_exp, CoveringGaugeGroup.last_exp, CircleLie.lie_exp]
    congr 1
    field_simp

@[simp] theorem dLie_toLift : toLift.dLie = ContinuousLinearMap.id ℝ GaugeAlgebra :=
  SmoothGroupHom.dLie_unique _ _ toLift_exp

end UniversalGaugeCover
end Yamabe.Monopole

namespace Yamabe.Monopole.CircleLie
open Manifolds

lemma exp_cover : (Lie.expHom Circle).IsCover := by
  refine .of_bijective_dLie ?_ ?_
  · exact Circle.exp_surjective
  · rw [Lie.dLie_expHom]
    exact Function.bijective_id

lemma exists_smooth_log {X : Type*} [TopologicalSpace X] [Space X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {f : X → Circle} {n} (hf : Smooth n f) :
    ∃ g : X → ℝ, Smooth n g ∧ ∀ x, Circle.exp (g x) = f x := by
  obtain ⟨g, hg, e⟩ := exp_cover.exists_lift hf
  exact ⟨fun x => (g x).toAdd, hg, e⟩

end Yamabe.Monopole.CircleLie

end

end OAI
