module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.OperationSemantics
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.CostTotals

/-!
# Submodularity of coordinate volumes

For split coordinates of any presentation, the incremental volume
has a layer presentation. When conditioning on more coordinates,
these presentations literally include in the corresponding ones
conditioned on fewer.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.Analysis
open scoped Classical

theorem Tablet.layer_literal {X : Type} [Fintype X] [DecidableEq X] (p : Tablet X)
    {s t u : Finset X} (h : Disjoint s t) (e : u ⊆ s)
    {f : ValuationType} {L : ℝ} (hl : 1 ≤ L) :
    (p.layer h).Literal (p.layer (h.mono_left e)) 1 f L := by
  refine ⟨_, p.clay.tinted_one hl, fun v y k => ?_⟩
  rw [Matrix.one_mulVec, Matrix.one_mulVec]
  rw [sol_layer] at k ⊢
  obtain ⟨x,a,b,c⟩ := k
  exact ⟨x,a, funext fun i => congrFun b ⟨i.val,e i.property⟩, c⟩

namespace Tray

variable {ι : Type} [Hot] (C : PriceSystem ι) {d : Bulk ι} {X : Frame ι}
    {p : ∀ i, Tablet (X i)} (r : Tray C.mood d X p)

lemma vol_weight (a) (h : FitsInk C.mood (fun i => (p i).clay) a) :
    vol (r.lat C) = trim C.U (fun i => (p i).weight (C.wheel i) (a i) / d i) :=
  r.vol_lat C h

variable {s t u : ∀ i, Finset (X i)}

lemma vol_layer (h : ∀ i, Disjoint (s i) (t i)) :
    vol ((r.proj s).lat C) + vol ((r.layer h).lat C) =
      vol ((r.proj (fun i => s i ∪ t i)).lat C) := by
  rw [vol_weight C (r.proj s) _ r.clay.std, vol_weight C (r.layer h) _ r.clay.std,
      vol_weight C (r.proj _) _ r.clay.std, ← trim_add]
  congr 1
  funext i
  rw [← add_div, Tablet.weight_layer]

lemma layer_le (h : ∀ i, Disjoint (s i) (t i)) (e : ∀ i, u i ⊆ s i) :
    (r.layer h).lat C ≤ (r.layer (fun i => (h i).mono_left (e i))).lat C :=
  le_literal C _ _ fun _ hp =>
    .of_forall fun i => Tablet.layer_literal _ (h i) (e i) (Real.one_le_exp (div_pos hp (C.t_pos i)).le)

theorem submodular (s u : ∀ i, Finset (X i)) :
    vol ((r.proj (fun i => s i ∪ u i)).lat C) + vol ((r.proj (fun i => s i ∩ u i)).lat C) ≤
      vol ((r.proj s).lat C) + vol ((r.proj u).lat C) := by
  let t i := u i \ s i
  let b i := s i ∩ u i
  have h i : Disjoint (s i) (t i) := Finset.disjoint_sdiff
  have e i : b i ⊆ s i := Finset.inter_subset_left
  let k i := (h i).mono_left (e i)
  let v a := vol ((r.proj a).lat C)
  have e1 : v s + vol ((r.layer h).lat C) = v (fun i => s i ∪ u i) :=
    (r.vol_layer C h).trans (congrArg v (by funext; simp [t]))
  have e2 : v b + vol ((r.layer k).lat C) = v u :=
    (r.vol_layer C k).trans (congrArg v (by
      funext; ext
      simp only [b,t,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
      tauto))
  change v _ + v b ≤ v s + v u
  rw [← e1, ← e2, add_assoc, add_comm _ (v b)]
  exact add_le_add le_rfl (add_le_add le_rfl (vol_mono (r.layer_le C h e)))

end Tray
end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
