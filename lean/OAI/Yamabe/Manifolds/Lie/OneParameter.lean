module
public import OAI.Yamabe.Manifolds.Lie.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
# Vector groups and one-parameter subgroups
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds
open Multiplicative

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Space X] [Space Y]
variable {n : ℕ∞}

instance : Space (Multiplicative Y) := ‹Space Y›
instance [Unparameterized Y] : Unparameterized (Multiplicative Y) := ‹Unparameterized Y›

lemma smooth_ofAdd : Smooth n (ofAdd : Y → Multiplicative Y) :=
  show Smooth n (id : Y → Y) from smooth_id

lemma smooth_toAdd : Smooth n (toAdd : Multiplicative Y → Y) :=
  show Smooth n (id : Y → Y) from smooth_id

@[jet]
lemma SmoothWithin.ofAdd {f : X → Y} {s : Set X} {x : X} (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun x => Multiplicative.ofAdd (f x)) s x := hf

@[jet]
lemma SmoothWithin.toAdd {f : X → Multiplicative Y} {s : Set X} {x : X} (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun x => Multiplicative.toAdd (f x)) s x := hf

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

instance : SmoothGroup (Multiplicative E) where
  smooth_mul := by
    change Smooth ⊤ (fun p : E × E => p.1 + p.2)
    exact smooth_iff.mpr (contDiff_fst.add contDiff_snd)
  smooth_inv := by
    change Smooth ⊤ (fun x : E => -x)
    exact smooth_iff.mpr contDiff_id.neg

def SmoothGroupHom.ofCLM (f : E →L[ℝ] F) : Multiplicative E →G Multiplicative F where
  toFun x := ofAdd (f x.toAdd)
  map_one' := congrArg ofAdd (map_zero f)
  map_mul' x y := congrArg ofAdd (map_add f x.toAdd y.toAdd)
  smooth' := smooth_ofAdd.comp ((smooth_iff.mpr f.contDiff).comp smooth_toAdd)

lemma SmoothGroupHom.ofCLM_apply (f : E →L[ℝ] F) (x : Multiplicative E) :
    SmoothGroupHom.ofCLM f x = ofAdd (f x.toAdd) := rfl

variable [CompleteSpace E] [CompleteSpace F]

@[reducible] instance : LieGroup (Multiplicative E) where
  data := {
    toSmoothGroup := inferInstance
    toUnparameterized := inferInstance
    Lie := E
    exp := ofAdd
    log := toAdd
    smooth_exp := smooth_ofAdd
    smoothAt_log := smooth_toAdd _
    exp_add_smul s t x := congrArg ofAdd (add_smul s t x)
    log_exp_eventually := .of_forall fun _ => rfl
    exp_log_eventually := .of_forall fun _ => rfl
  }
  mark := id
  valid_domain := {
    one := rfl
    isOpen := by simp
    smoothAt_log _ := smooth_toAdd _
    exp_log _ := rfl
    log_exp_eventually _ := .of_forall fun _ => rfl
  }

lemma Lie.exp_multiplicative (x : E) : Lie.exp (Multiplicative E) x = ofAdd x := rfl
lemma Lie.log_multiplicative (x : Multiplicative E) :
    Lie.log (Multiplicative E) x = x.toAdd := rfl

@[simp]
lemma SmoothGroupHom.dLie_ofCLM (f : E →L[ℝ] F) : (SmoothGroupHom.ofCLM f).dLie = f :=
  dLie_unique _ _ fun _ => rfl

namespace Lie

variable (G : Type*) [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

def oneParameterGroup (x : Lie G) : Multiplicative ℝ →G G where
  toFun t := exp G (t.toAdd • x)
  map_one' := by simp
  map_mul' s t := exp_add_smul G s.toAdd t.toAdd x
  smooth' := (smooth_exp G).comp
    ((smooth_iff.mpr (ContinuousLinearMap.toSpanSingleton ℝ x).contDiff).comp smooth_toAdd)

lemma oneParameterGroup_apply (x : Lie G) (t : Multiplicative ℝ) :
    oneParameterGroup G x t = exp G (t.toAdd • x) := rfl

@[simp]
lemma dLie_oneParameterGroup (x : Lie G) :
    (oneParameterGroup G x).dLie = ContinuousLinearMap.toSpanSingleton ℝ x :=
  SmoothGroupHom.dLie_unique _ _ fun _ => rfl

variable [IsMulCommutative G]

def expHom : Multiplicative (Lie G) →G G where
  toFun x := exp G x.toAdd
  map_one' := exp_zero G
  map_mul' x y := exp_add G x.toAdd y.toAdd
  smooth' := (smooth_exp G).comp smooth_toAdd

lemma expHom_apply (x : Multiplicative (Lie G)) :
    expHom G x = exp G x.toAdd := rfl

@[simp]
lemma dLie_expHom : (expHom G).dLie = .id ℝ _ :=
  SmoothGroupHom.dLie_unique _ _ fun _ => rfl

end Lie
end Yamabe.Manifolds

end

end

end OAI
