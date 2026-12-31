module

public import OAI.NumberTheory.Langlands.Stock.Step
import OAI.NumberTheory.Langlands.Stock.StepProof.StepCtrl
import OAI.NumberTheory.Langlands.Stock.StepSplit

/-! Assembly of stepped stock. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Stock.StepProof

open scoped Ac

variable {I : Type} (U : UFrame I) {H : I → Ac.{0}} [∀ i, Abel (H i)]
  [∀ i, Tensor (H i)] [∀ i, Measured (H i)] [∀ i, TensorMeasured (H i)]
  {S : I → Store.{0}} (W : ∀ i, Stock (H i) (S i)) [∀ i, (W i).Sound]
  [Serre.Available.{0}] (h : ∀ i, (W i).F.Scales 1)

local notation "P" => U.ranked H
local notation "Q" => U.ranked fun i => C (W i)
local notation "G" => Step.functor U W h

local notation "B" => batch U W h
local notation "A" => TensorPP.active (ULPlan.Batch.echo B)
local notation "j" => seq U
local notation "D" => desk U W h

variable {X Y Z : (U.ranked H).cat}

private def port : Porthole G where
  ten := ten U W h
  W := 1
  pos := one_pos
  unit := by rw [(Step.functor_scales U W h).len_eq, len_tUnit]
  sz {X} p Y := by
    have e := tendsto_nhds_unique (U.ranked_transfers H Y)
      (U.tendsto_spoolMass (mass H) (j Y))
    rw [div_one, (Step.functor_scales U W h).len_eq, e]
    exact (B).echo_len (j X) (j Y) p

private theorem avail (r : ℝ) (hr : 0 ≤ r) : ∃ X, (port U W h).rank X = r := by
  choose X t using fun i => Sound.avail (W := W i) _ hr
  have k i : len _ (X i) = r := by rw [← (h i).len_eq, len_eq, t]
  refine ⟨(P).obj X ⟨r, Filter.Eventually.of_forall fun i => (k i).le⟩, ?_⟩
  change len _ (G _) / 1 = _
  rw [div_one, (Step.functor_scales U W h).len_eq]
  exact tendsto_nhds_unique (U.ranked_transfers H _)
    (tendsto_const_nhds.congr fun i => (k i).symm)

private def make : Step U W h where
  port := port U W h
  ctrl := ctrl U W h
  cyl_sub X Y s := (B).cylSb_sub (j X) (j Y) s
  wr_map X Y Z f :=
    (wr U W h _ Z).trans ((B).wr_map (j X) (j Y) (j Z) f)
  wl_map X Y Z f :=
    (wl U W h X _).trans ((B).wl_map (j X) (j Y) (j Z) f)
  move_sub m X s := (B).run_cls_sub (fun i => (W i).ctrl) m (j X) s
  move_map m X Y f :=
    (move U W h (U.cls m) _).trans ((B).move_map (fun i => (W i).ctrl)
      m (frac U W h) (j X) (j Y) f)
  sound := ⟨rfl, avail U W h, rich U W, split U W⟩
  map_surjective := raw_onto U W

end OAI.NumberTheory.Langlands.Stock.StepProof

namespace OAI.NumberTheory.Langlands.Stock

public theorem stepLaw : StepLaw where
  exists_step {_} U {_} _ _ _ _ {_} W _ h _ := ⟨StepProof.make U W h⟩

end OAI.NumberTheory.Langlands.Stock
