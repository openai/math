module

import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Fold
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Fold through tensor operations
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Tender

open scoped Ac
open ArithmeticIntersections Arith Spindle Filter Topology

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y Z : Clear U R}
  {a : Nozzle D X} {b : Nozzle D Y} {c : Nozzle D Z}
  {e : IsoA X Y} {e' : IsoA Y Z}

namespace Fold

theorem tensor {X' Y' : Clear U R} {a' : Nozzle D X'} {b' : Nozzle D Y'}
    {e' : IsoA X' Y'} (h : Fold a b e) (h' : Fold a' b' e') :
    Fold (a.tensor a') (b.tensor b') (e.tensor e') where
  diff := by
    have hl := h.diff.add h'.diff
    rw [add_zero] at hl
    exact hl.congr fun _ => sub_add_sub_comm ..
  push := by
    obtain ⟨f,hf,hp⟩ := h.push
    obtain ⟨g,hg,hq⟩ := h'.push
    refine ⟨fun i => (f i).tensor (g i),?_,?_⟩
    · change _ = e.hom ⊗ₐ e'.hom
      rw [← hf, ← hg]
      exact (clearPlan U R).map_tensor ..
    filter_upwards [hp,hq] with i hi hj
    have eq : R.nGen.map ((f i).tensor (g i)).hom =
        R.nGen.map (f i).hom ⊗ₐ R.nGen.map (g i).hom :=
      Bundle.map_tensor (purse X i) (purse X' i) (purse Y i) (purse Y' i)
        (R.nObj.map (f i).hom) (R.nObj.map (g i).hom)
    rw [cut_tensor, cut_tensor, eq, Sb.push_tensor, hi, hj]

theorem move [TopologicalSpace G] {z : I → TimeGroup G} {w : TimeGroup G}
    (h : Fold a b e) (hz : Tendsto z U.f (𝓝 w)) :
    Fold (a.move z) (b.move z) e where
  diff := by
    have hl := ((TimeGroup.continuous_scale.tendsto _).comp hz).mul h.diff
    rw [mul_zero] at hl
    exact hl.congr fun _ => mul_sub ..
  push := by
    obtain ⟨f,hf,hp⟩ := h.push
    refine ⟨f,hf,?_⟩
    filter_upwards [hp] with i hi
    have ht : D.sub.sys.map (f i).hom (a.k i) = b.k i := D.sub.incl.injective hi
    have hm := (D.action.act (z i)).app_map (f i).hom (a.k i)
    rw [ht] at hm
    exact congrArg D.sub.incl.app hm.symm

variable (a b c)

theorem assoc : Fold ((a.tensor b).tensor c) (a.tensor (b.tensor c)) (tAssoc X Y Z) := by
  refine ⟨by simp [Nozzle.tensor, add_assoc],
    fun i => tAssoc (X.rep i) (Y.rep i) (Z.rep i), (clearPlan U R).map_tAssoc_hom ..,
    .of_forall fun i => ?_⟩
  have e : R.nGen.map (tAssoc (X.rep i) (Y.rep i) (Z.rep i)).hom =
      (tAssoc ((Dye X).rep i) ((Dye Y).rep i) ((Dye Z).rep i)).hom :=
    Bundle.map_tAssoc_hom (purse X i) (purse Y i) (purse Z i)
  rw [e, cut_tensor, cut_tensor, cut_tensor, cut_tensor]
  exact Sb.assoc_push_tensor ..

theorem braid : Fold (a.tensor b) (b.tensor a) (tBraid X Y) := by
  refine ⟨by simp [Nozzle.tensor, add_comm],
    fun i => tBraid (X.rep i) (Y.rep i), (clearPlan U R).map_tBraid_hom ..,
    .of_forall fun i => ?_⟩
  have e : R.nGen.map (tBraid (X.rep i) (Y.rep i)).hom =
      (tBraid ((Dye X).rep i) ((Dye Y).rep i)).hom :=
    Bundle.map_tBraid_hom (purse X i) (purse Y i)
  rw [e, cut_tensor, cut_tensor]
  exact Sb.braid_push_tensor ..

theorem runit : Fold (a.tensor (.idle ..)) a (tRUnit X) := by
  refine ⟨by simp [Nozzle.tensor, Nozzle.idle],
    fun i => tRUnit (X.rep i), (clearPlan U R).map_tRUnit_hom ..,
    .of_forall fun i => ?_⟩
  have e : R.nGen.map (tRUnit (X.rep i)).hom = (tRUnit ((Dye X).rep i)).hom :=
    Bundle.map_tRUnit_hom (purse X i)
  rw [e, cut_tensor, cut_idle]
  exact Sb.runit_push_tensor ..

end Fold

theorem nozzle_ext {a a' : Nozzle D X} (hc : a.c = a'.c) (hk : ∀ i, a.cut i = a'.cut i) :
    a = a' := by
  have h : a.k = a'.k := funext fun i => D.sub.incl.injective (hk i)
  cases a; cases a'
  exact congrArg₂ _ hc h

theorem idle_tensor (X Y : Clear U R) :
    (Nozzle.idle D X).tensor (.idle D Y) = .idle D (X ⊗ₒ Y) := by
  refine nozzle_ext (funext fun _ => add_zero _) fun i => ?_
  rw [cut_tensor, cut_idle, cut_idle, cut_idle]
  exact Sb.top_tensor_top ..

theorem idle_move (X : Clear U R) (z : I → TimeGroup G) :
    (Nozzle.idle D X).move z = .idle D X :=
  nozzle_ext (funext fun _ => mul_zero _)
    (fun i => congrArg D.sub.incl.app ((D.action.act (z i)).app_top))

theorem tensor_move (a : Nozzle D X) (b : Nozzle D Y) (z : I → TimeGroup G) :
    (a.tensor b).move z = (a.move z).tensor (b.move z) :=
  nozzle_ext (funext fun _ => mul_add ..)
    (fun i => congrArg D.sub.incl.app ((D.action.act (z i)).app_rect (a.k i) (b.k i)))

end Tender
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
