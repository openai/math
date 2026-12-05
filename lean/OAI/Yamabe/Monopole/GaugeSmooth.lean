module

public import OAI.Yamabe.Monopole.GaugeFactors
public import OAI.Yamabe.Monopole.GaugeCoveringGroup
public import OAI.Yamabe.Monopole.QuaternionGroup
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups
public import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

/-! The lifted gauge group as a Lie group modeled on `GaugeAlgebra`. -/

open Manifolds Filter Topology

namespace CoveringGaugeGroup

instance : Space CoveringGaugeGroup := (inferInstance : Space ((Fin 3 → Sp1) × Circle))
instance : Unparameterized CoveringGaugeGroup :=
    (inferInstance : Unparameterized ((Fin 3 → Sp1) × Circle))

variable {X : Type*} [TopologicalSpace X] [Space X]
  {n : ℕ∞} {s : Set X} {x : X} {f : X → CoveringGaugeGroup}

theorem sw_iff :
    SmoothWithin n f s x ↔ (∀ i, SmoothWithin n (fun y => pr i (f y)) s x) ∧ SmoothWithin n (fun y => last (f y)) s x := by
  change SmoothWithin n (fun y => equiv (f y)) s x ↔ _
  constructor
  · exact fun h => ⟨h.fst.apply, h.snd⟩
  · rintro ⟨h, h'⟩
    have hg : SmoothWithin n (fun y => (equiv (f y)).1) s x := smoothWithin_pi.mpr h
    exact hg.prodMk h'

theorem smooth_iff :
    Smooth n f ↔ (∀ i, Smooth n (fun y => pr i (f y))) ∧ Smooth n (fun y => last (f y)) :=
  ⟨fun h => ⟨fun i x => (sw_iff.mp (h x)).1 i, fun x => (sw_iff.mp (h x)).2⟩,
   fun ⟨h,h'⟩ x => sw_iff.mpr ⟨fun i => h i x, h' x⟩⟩

theorem smooth_pr (i : Fin 3) : Smooth n (pr i) :=
  (smooth_iff.mp (smooth_id (X := CoveringGaugeGroup) (n := n))).1 i

theorem smooth_last : Smooth n last :=
  (smooth_iff.mp (smooth_id (X := CoveringGaugeGroup) (n := n))).2

@[jet] theorem sw_pr (i : Fin 3) (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => pr i (f y)) s x := (sw_iff.mp hf).1 i

@[jet] theorem sw_last (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => last (f y)) s x := (sw_iff.mp hf).2

@[jet] theorem sw_mk {g : X → Fin 3 → Sp1} {c : X → Circle}
    (hg : SmoothWithin n g s x) (hc : SmoothWithin n c s x) : SmoothWithin n (fun y => mk (g y) (c y)) s x :=
  sw_iff.mpr ⟨smoothWithin_pi.mp hg, hc⟩

theorem smooth_incl (i : Fin 3) : Smooth n (incl i) := by
  apply smooth_iff.mpr
  simp only [pr_incl, last_incl]
  refine ⟨fun j => ?_, smooth_const⟩
  by_cases h : j = i
  · simp only [ite_eq_left h]; exact smooth_id
  · simp only [ite_eq_right h]; exact smooth_const

theorem smooth_circle : Smooth n circle :=
  smooth_iff.mpr ⟨fun _ => smooth_const, smooth_id⟩

instance : SmoothGroup CoveringGaugeGroup where
  smooth_mul := by
    apply smooth_iff.mpr
    simp only [map_mul]
    exact ⟨fun i => ((smooth_pr i).comp smooth_fst).gmul ((smooth_pr i).comp smooth_snd),
      (smooth_last.comp smooth_fst).gmul (smooth_last.comp smooth_snd)⟩
  smooth_inv := by
    apply smooth_iff.mpr
    simp only [map_inv]
    exact ⟨fun i => (smooth_pr i).ginv, smooth_last.ginv⟩

def prG (i : Fin 3) : CoveringGaugeGroup →G Sp1 := ⟨pr i, smooth_pr i⟩
def lastG : CoveringGaugeGroup →G Circle := ⟨last, smooth_last⟩
def inclG (i : Fin 3) : Sp1 →G CoveringGaugeGroup := ⟨incl i, smooth_incl i⟩
def circleG : Circle →G CoveringGaugeGroup := ⟨circle, smooth_circle⟩

@[simp] theorem prG_apply (i : Fin 3) (g : CoveringGaugeGroup) : prG i g = pr i g := rfl
@[simp] theorem lastG_apply (g : CoveringGaugeGroup) : lastG g = last g := rfl
@[simp] theorem inclG_apply (i : Fin 3) (a : Sp1) : inclG i a = incl i a := rfl
@[simp] theorem circleG_apply (c : Circle) : circleG c = circle c := rfl

@[no_expose] def ex (x : GaugeAlgebra) : CoveringGaugeGroup :=
  mk (fun i => Lie.exp Sp1 (GaugeAlgebra.pr i x)) (Lie.exp Circle (GaugeAlgebra.last x))

@[no_expose] def lg (g : CoveringGaugeGroup) : GaugeAlgebra :=
  GaugeAlgebra.mk (fun i => Lie.log Sp1 (pr i g)) (Lie.log Circle (last g))

theorem smooth_ex : Smooth ⊤ ex := by
  apply smooth_iff.mpr
  exact ⟨fun i => (Lie.smooth_exp Sp1).comp (.of_contDiff (GaugeAlgebra.pr i).contDiff),
    (Lie.smooth_exp Circle).comp (.of_contDiff GaugeAlgebra.last.contDiff)⟩

theorem sa_lg : SmoothAt ⊤ lg 1 := by
  have h : SmoothAt ⊤ (fun g i => Lie.log Sp1 (pr i g)) 1 := by
    refine smoothAt_pi.mpr fun i => ?_
    exact (Lie.smoothAt_log Sp1).comp_of_eq (smooth_pr i 1) rfl
  have h' : SmoothAt ⊤ (fun g => Lie.log Circle (last g)) 1 :=
    (Lie.smoothAt_log Circle).comp_of_eq (smooth_last 1) rfl
  exact (Smooth.of_contDiff GaugeAlgebra.equiv.symm.contDiff).comp_smoothAt (h.prodMk h')

theorem lg_ex : ∀ᶠ x in 𝓝 0, lg (ex x) = x := by
  have h : ∀ᶠ x in 𝓝 (0:GaugeAlgebra), ∀ i, Lie.log Sp1 (Lie.exp Sp1 (GaugeAlgebra.pr i x)) = GaugeAlgebra.pr i x :=
    eventually_all.mpr fun i =>
      ((GaugeAlgebra.pr i).continuous.tendsto 0).eventually (Lie.log_exp_ee Sp1)
  filter_upwards [h, (GaugeAlgebra.last.continuous.tendsto 0).eventually (Lie.log_exp_ee Circle)] with x hx hx'
  exact GaugeAlgebra.ext_pr hx hx'

theorem ex_lg : ∀ᶠ g in 𝓝 1, ex (lg g) = g := by
  have h : ∀ᶠ g in 𝓝 (1:CoveringGaugeGroup), ∀ i, Lie.exp Sp1 (Lie.log Sp1 (pr i g)) = pr i g :=
    eventually_all.mpr fun i =>
      ((continuous_pr i).tendsto 1).eventually (Lie.exp_log_ee Sp1)
  filter_upwards [h, (continuous_last.tendsto 1).eventually (Lie.exp_log_ee Circle)] with g hg hg'
  exact ext hg hg'

theorem ex_add_smul (r t : ℝ) (x : GaugeAlgebra) :
    ex ((r+t) • x) = ex (r • x) * ex (t • x) := by
  apply ext
  · intro i; exact Lie.exp_add_smul Sp1 r t (GaugeAlgebra.pr i x)
  · exact Lie.exp_add_smul Circle r t (GaugeAlgebra.last x)

@[reducible] instance : LieGroup CoveringGaugeGroup :=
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

example : Lie CoveringGaugeGroup = GaugeAlgebra := by with_reducible rfl

@[simp] theorem pr_exp (i : Fin 3) (x : GaugeAlgebra) : pr i (Lie.exp CoveringGaugeGroup x) = Lie.exp Sp1 (GaugeAlgebra.pr i x) := by rfl
@[simp] theorem last_exp (x : GaugeAlgebra) : last (Lie.exp CoveringGaugeGroup x) = Lie.exp Circle (GaugeAlgebra.last x) := by rfl

@[simp] theorem pr_log (i : Fin 3) (g : CoveringGaugeGroup) :
    GaugeAlgebra.pr i (Lie.log CoveringGaugeGroup g) = Lie.log Sp1 (pr i g) := by rfl
@[simp] theorem last_log (g : CoveringGaugeGroup) :
    GaugeAlgebra.last (Lie.log CoveringGaugeGroup g) = Lie.log Circle (last g) := by rfl

end CoveringGaugeGroup

end Yamabe.Monopole

end

end

end OAI
