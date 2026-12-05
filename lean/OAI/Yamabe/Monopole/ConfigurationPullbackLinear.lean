module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Monopole.Pullback

namespace OAI

/-! # Pointwise algebra of pullback and gauge actions -/

public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe
open Manifolds Monopole

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type} [TopologicalSpace Y] [Space Y]
  {F : Type} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Monopole.Configuration

section
variable (f : X → Y) (z z' : Configuration Y) (s : Set X)

theorem pullW_A : (pullW f z s).A = Connection.pullWithin f s z.A := rfl
theorem pullW_v : (pullW f z s).v = z.v ∘ f := rfl

theorem pullW_apply (x : X) :
    pullW f z s x = (z.A (f x) ∘L diffWithin f s x, z.v (f x)) := rfl

theorem pullW_eq {z z' : Configuration Y} {x : X} (h : z (f x) = z' (f x)) :
    pullW f z s x = pullW f z' s x := by
  simp only [pullW_apply, A_apply, v_apply, h]

-- linearity
theorem pullW_zero : pullW f (0 : Configuration Y) s = 0 := rfl

theorem pullW_add :
    pullW f (z + z') s = pullW f z s + pullW f z' s := rfl

theorem pullW_sub :
    pullW f (z - z') s = pullW f z s - pullW f z' s := rfl

theorem pullW_smul (r : ℝ) :
    pullW f (r • z) s = r • pullW f z s := rfl

end

variable (k l : X → SpinGaugeGroup) (z z' : Configuration X)

theorem linAct_apply (x : X) : linAct k z x = SpinGaugeGroup.cfgAct X (k x) (z x) := rfl

theorem linAct_A :
    (linAct k z).A = fun x => (SpinGaugeGroup.adGauge (k x)).toContinuousLinearMap ∘L z.A x := rfl

theorem linAct_v :
    (linAct k z).v = fun x => SpinGaugeGroup.pos (k x) (z.v x) := rfl

theorem linAct_zero : linAct k (0 : Configuration X) = 0 :=
  funext fun _ => map_zero (SpinGaugeGroup.cfgAct X _)

theorem linAct_add : linAct k (z + z') = linAct k z + linAct k z' :=
  funext fun _ => map_add (SpinGaugeGroup.cfgAct X _) _ _

theorem linAct_sub : linAct k (z - z') = linAct k z - linAct k z' :=
  funext fun _ => map_sub (SpinGaugeGroup.cfgAct X _) _ _

theorem linAct_smul (r : ℝ) : linAct k (r • z) = r • linAct k z :=
  funext fun _ => map_smul (SpinGaugeGroup.cfgAct X _) _ _

theorem linAct_one : linAct 1 z = z := by
  funext x
  rw [linAct_apply, Pi.one_apply, SpinGaugeGroup.cfgAct, map_one, map_one]; rfl

theorem linAct_mul : linAct (k*l) z = linAct k (linAct l z) := by
  funext x
  rw [linAct_apply, Pi.mul_apply, SpinGaugeGroup.cfgAct, map_mul, map_mul]; rfl

theorem pullW_linAct (f : X → Y) (k : Y → SpinGaugeGroup) (z : Configuration Y) (s : Set X) :
    pullW f (linAct k z) s = linAct (k ∘ f) (pullW f z s) := rfl

end Monopole.Configuration

namespace Manifolds.Bundle

variable (B C : Bundle X SpinGaugeGroup) (k : X → SpinGaugeGroup) (z z' : Configuration X) (s : Set X)

theorem actWithin_A :
    (B.actWithin C k z s).A = B.adjointGaugeBundle.gaugeWithin C.adjointGaugeBundle (SpinGaugeGroup.adj ∘ k) z.A s := rfl

theorem actWithin_v :
    (B.actWithin C k z s).v = fun x => SpinGaugeGroup.pos (k x) (z.v x) := rfl

theorem actWithin_eq_linAct_add :
    B.actWithin C k z s = Configuration.linAct k z + B.actWithin C k 0 s := by
  apply Configuration.ext
  · funext x
    rw [Configuration.add_A, Configuration.linAct_A, Pi.add_apply, actWithin_A, actWithin_A,
        gaugeWithin, gaugeWithin, Configuration.zero_A, Pi.zero_apply, ContinuousLinearMap.comp_zero,
        zero_add]
    rfl
  · funext x
    simp [actWithin_v, Configuration.linAct_v]

theorem actWithin_add :
    B.actWithin C k (z + z') s = B.actWithin C k z s + Configuration.linAct k z' := by
  rw [B.actWithin_eq_linAct_add C k z s, B.actWithin_eq_linAct_add C k (z + z') s, Configuration.linAct_add,
    add_right_comm]

theorem actWithin_sub_actWithin :
    B.actWithin C k z s - B.actWithin C k z' s = Configuration.linAct k (z-z') := by
  rw [B.actWithin_eq_linAct_add C k z s, B.actWithin_eq_linAct_add C k z' s, Configuration.linAct_sub,
    add_sub_add_right_eq_sub]

theorem actWithin_eq {z z' : Configuration X} {x : X} (h : z x = z' x) :
    B.actWithin C k z s x = B.actWithin C k z' s x := by
  rw [B.actWithin_eq_linAct_add C k z s, B.actWithin_eq_linAct_add C k z' s]
  simp only [Pi.add_apply, Configuration.linAct_apply, h]

theorem act_add : B.act C k (z + z') = B.act C k z + Configuration.linAct k z' :=
  B.actWithin_add _ _ _ _ _

theorem act_sub_act : B.act C k z - B.act C k z' = Configuration.linAct k (z-z') :=
  B.actWithin_sub_actWithin _ _ _ _ _

end Manifolds.Bundle

namespace Monopole.Output

variable {Z : Type} (k l : Z → SpinGaugeGroup) (v w : Output Z)

theorem act_apply (x : Z) : act k v x = SpinGaugeGroup.out (k x) (v x) := rfl

theorem act_zero : act k 0 = 0 := funext fun _ => map_zero _

theorem act_add : act k (v + w) = act k v + act k w :=
  funext fun _ => map_add (SpinGaugeGroup.out _) _ _

theorem act_sub : act k (v - w) = act k v - act k w :=
  funext fun _ => map_sub (SpinGaugeGroup.out _) _ _

theorem act_smul (r : ℝ) : act k (r • v) = r • act k v :=
  funext fun _ => map_smul (SpinGaugeGroup.out _) _ _

theorem act_one : act 1 v = v := by
  funext x
  rw [act_apply, Pi.one_apply, map_one]; rfl

theorem act_mul : act (k*l) v = act k (act l v) := by
  funext x
  rw [act_apply, Pi.mul_apply, map_mul]; rfl

end Monopole.Output
end Yamabe

end

end OAI
