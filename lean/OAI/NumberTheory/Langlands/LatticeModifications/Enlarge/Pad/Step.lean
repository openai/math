module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad.Supply
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Step.StepPack

/-!
# Tagged copies at an internal step

The tag condition even holds at every component.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad

open Expand

variable {α I : Type} (U : UFrame I) {S : I → Store.{0}}
  {B : ∀ i, ChartBook (S i)}
  {G : I → Ac.{0}} [∀ i, Abel (G i)] [∀ i, Tensor (G i)]
  [∀ i, Measured (G i)] [∀ i, TensorMeasured (G i)]
  {K : ∀ i, PackOn (B i) (G i)} (hK : ∀ i, (K i).Small (len _))

-- As in `store_tiny_lift` for tiny regions.
private theorem bank_lift {r} (hr : (U.store S).Bank r) :
    ∃ b, U.cls b = r ∧ ∀ i, (S i).Bank (b i) := by
  classical
  obtain ⟨a, rfl⟩ := U.cls_surjective r
  refine ⟨fun i => if (S i).Bank (a i) then a i else ⊤,
    U.cls_eq.mpr (((U.store_bank S _).mp hr).mono fun _ h => ite_eq_left h), fun i => ?_⟩
  dsimp only
  split
  · assumption
  · exact (S i).bank_top

theorem HasCopies.step [Serre.Available.{0}] {tag : ∀ i, α → (B i).Chart → Prop}
    (h : ∀ i, HasCopies (K i) (tag i)) :
    HasCopies (Step.pack (U := U) hK) (fun x a => ∀ i, tag i x (a i)) where
  disjoint hne hx hy :=
    (U.cls_disjoint ..).mpr (Filter.Eventually.of_forall fun i => (h i).disjoint hne (hx i) (hy i))
  find x a _ hr := by
    obtain ⟨b, rfl, hb⟩ := bank_lift U hr
    choose c tagc le e using fun i => (h i).find x (a i) (hb i)
    exact ⟨c, tagc, Filter.Eventually.of_forall le, ⟨(U.ranked _).iso _ _ (fun i => (e i).some)⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad
