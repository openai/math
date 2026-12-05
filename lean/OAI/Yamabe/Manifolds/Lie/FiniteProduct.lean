module
public import OAI.Yamabe.Manifolds.Lie.Exponential

namespace OAI

/-!
# Finite product Lie groups
Pointwise instances so `LieCharts` charts are product charts.
-/
@[expose] public noncomputable section
namespace Yamabe.Manifolds

open Filter Set
open scoped Topology

variable {ι : Type*} [Fintype ι]
  (G : ι → Type*) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, Space (G i)]
  {H : Type*} [Group H] [TopologicalSpace H] [Space H]

instance instSmoothGroupPi [∀ i, SmoothGroup (G i)] : SmoothGroup (∀ i, G i) where
  smooth_mul := smooth_pi.mpr fun i => (smooth_fst.apply i).gmul (smooth_snd.apply i)
  smooth_inv := smooth_pi.mpr fun i => (smooth_apply i).ginv

namespace SmoothGroupHom

def eval (i) : (∀ i, G i) →G G i :=
  ⟨Pi.evalMonoidHom G i, smooth_apply i⟩

@[simp] theorem eval_apply (i) (x) : eval G i x = x i := rfl

variable {G}

def pi (f : ∀ i, H →G G i) : H →G (∀ i, G i) where
  toFun x i := f i x
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  smooth' := smooth_pi.mpr fun i => (f i).smooth

@[simp] theorem pi_apply (f : ∀ i, H →G G i) (x i) : pi f x i = f i x := rfl

end SmoothGroupHom

variable [∀ i, LieGroup (G i)]

theorem Lie.pi_ee {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {x : ∀ i, X i} {f : ∀ i, X i → X i}
    (hf : ∀ i, ∀ᶠ y in 𝓝 (x i), f i y = y) :
    ∀ᶠ z in 𝓝 x, (fun i => f i (z i)) = z := by
  filter_upwards [eventually_all.mpr (fun i => ((continuous_apply i).tendsto x).eventually (hf i))]
    with z h using funext h

open Lie in
@[reducible] instance instLGroupPi : LieGroup (∀ i, G i) where
  data := {
    toSmoothGroup := inferInstance
    toUnparameterized := inferInstance
    Lie := ∀ i, Lie (G i)
    exp x i := Lie.exp (G i) (x i)
    log g i := Lie.log (G i) (g i)
    smooth_exp := smooth_pi.mpr fun i => (smooth_exp _).comp (smooth_apply i)
    smoothAt_log := smoothAt_pi.mpr fun i =>
      have h : SmoothAt ⊤ (Lie.log (G i)) ((1 : ∀ i, G i) i) := smoothAt_log _
      h.comp (smoothAt_id.apply i)
    log_exp_eventually := pi_ee fun i => log_exp_ee (G i)
    exp_log_eventually := pi_ee fun i => exp_log_ee (G i)
    exp_add_smul s t x := funext fun i => exp_add_smul (G i) s t (x i)
  }
  mark g i := LieGroup.mark (g i)
  valid_domain := by
    have ok (i) := LieGroup.valid_domain (G := G i)
    refine ⟨funext fun i => (ok i).one, ?_, ?_, ?_, ?_⟩
    · simp only [funext_iff, ofPred_forall]
      exact isOpen_iInter_of_finite fun i => (ok i).isOpen.preimage (continuous_apply i)
    · intro g hg
      exact smoothAt_pi.mpr fun i => ((ok i).smoothAt_log (congrFun hg i)).comp (smoothAt_id.apply i)
    · intro g hg
      exact funext fun i => (ok i).exp_log (congrFun hg i)
    · intro g hg
      exact pi_ee fun i => (ok i).log_exp_eventually (congrFun hg i)

theorem Lie.exp_pi (x : ∀ i, Lie (G i)) (i) :
    Lie.exp (∀ i, G i) x i = Lie.exp (G i) (x i) := rfl

theorem Lie.log_pi (g : ∀ i, G i) (i) :
    Lie.log (∀ i, G i) g i = Lie.log (G i) (g i) := rfl

namespace SmoothGroupHom

@[simp] theorem dLie_eval (i) : (eval G i).dLie = ContinuousLinearMap.proj i :=
  dLie_unique _ _ fun _ => rfl

variable {G} [LieGroup H]

@[simp] theorem dLie_pi (f : ∀ i, H →G G i) :
    (pi f).dLie = ContinuousLinearMap.pi (fun i => (f i).dLie) :=
  dLie_unique _ _ fun x => funext fun i => (f i).map_exp x

end SmoothGroupHom
end Yamabe.Manifolds

end

end OAI
