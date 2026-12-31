module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Pairs
public import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
public import OAI.NumberTheory.Langlands.ULPlan.Tensor
public import OAI.NumberTheory.Langlands.ULPlan.Fun
import OAI.NumberTheory.Langlands.ULPlan.Roof
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AdditiveTensorCategories
import OAI.NumberTheory.Langlands.BiproDefs

/-! # Packet condition on good subcategories lifts at a step -/

namespace OAI.NumberTheory.Langlands.ULPlan

open Law LatticeModifications.Ocarina Filter
open scoped Ac Topology

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] (P : ULPlan U C)

-- As in Stock.Step.
private lemma sum_over (X Y : P.cat)
    {J : Type} [Fintype J] (f : J → ∀ i, Mor (X.rep i) (Y.rep i)) :
    P.map X Y (fun i => ∑ j, f j i) = ∑ j, P.map X Y (f j) := by
  let a : _ →+ Mor X Y := ⟨⟨P.map X Y,P.map_zero' X Y⟩, P.map_add X Y⟩
  change a _ = ∑ j, a (f j)
  rw [← map_sum]
  exact congrArg _ (funext fun i => (Finset.sum_apply i ..).symm)

variable [∀ i, SemTensor (C i)] [P.full.MulClosed] [P.Monoidal]
  {A : Ac.{0}} [Abel A] [Measured A] [Tensor A]
  (F : ∀ i, AF A (C i)) (ok : ∀ a, P.ok fun i => F i a)
  {L : Length P.cat ℝ} {l : ∀ i, Length (C i) ℝ}

local notation "J" => P.into F ok

public theorem pairs_into (t : P.Transfers l L)
    (G : ∀ i, C i → Prop)
    (gs : ∀ i {X Y} (f : Mor X Y), f.Monic → G i Y → G i X)
    (gb : ∀ i {X Y}, G i X → G i Y → G i (bip X Y))
    (h : ∀ i {X Y}, G i X → G i Y → Pairs (F i) (l i) X Y)
    {X Y : P.cat} (gx : ∀ i, G i (X.rep i)) (gy : ∀ i, G i (Y.rep i)) :
    Pairs J L X Y := by
  intro n g
  obtain ⟨W,s,f,gw,us,hs⟩ := P.roofs_good G gs gb gx gy g
  have lim (q : Fmt A (Fin n)) :
      Tendsto (fun i => (l i).rk (∑ j, f j i ⊗ₐ (F i).map (q.arr j))) U.f
        (𝓝 (L.rk (∑ j, g j ⊗ₐ (J).map (q.arr j)))) := by
    have e : (P.map W X s ▷ₐ J q.src).Epic :=
      (us.iso.tensor (.refl _)).hom_epic
    rw [← L.rk_epic_seq e]
    have k := t.rk (W ⊗ₒ J q.src) (Y ⊗ₒ J q.tgt)
      (fun i => ∑ j, f j i ⊗ₐ (F i).map (q.arr j))
    rw [sum_over] at k
    simp only [Mor.seq_sum,tMap_seq_tMap,Mor.aid_seq,hs,into_map,← P.map_tensor]
    exact k
  rw [← L.iso us.iso]
  exact isClosed_closure.mem_of_tendsto
    ((t W).prodMk_nhds ((t Y).prodMk_nhds (tendsto_pi_nhds.mpr lim)))
    (.of_forall fun i => h i (gw i) (gy i) n (fun j => f j i))

end OAI.NumberTheory.Langlands.ULPlan
