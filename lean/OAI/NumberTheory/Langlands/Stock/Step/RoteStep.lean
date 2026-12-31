module

public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.UFrame.Moves
public import OAI.NumberTheory.Langlands.Stock.Step

/-! # Admissibility at a rank step -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Stock.Step

open Law Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]

private lemma over_sum {C : I → Ac.{0}} [∀ i, Abel (C i)]
    (P : ULPlan U C) (X Y : P.cat)
    {J : Type} [Fintype J] (f : J → ∀ i, Mor (X.rep i) (Y.rep i)) :
    P.map X Y (fun i => ∑ j, f j i) = ∑ j, P.map X Y (f j) := by
  let a : _ →+ Mor X Y := ⟨⟨P.map X Y,P.map_zero' X Y⟩, P.map_add X Y⟩
  change a _ = ∑ j, a (f j)
  rw [← map_sum]
  exact congrArg _ (funext fun i => (Finset.sum_apply i ..).symm)

variable {A B : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    {S : I → Store.{0}} {W : ∀ i, Stock A (S i)} {d : ∀ i, (W i).F.Scales 1}
    (R : Step U W d) [Tensor B] (r : TFun B A)

local notation "P" => U.ranked (fun _ => A)
local notation "Q" => U.ranked (fun i => C (W i))
local notation "v" => r.seq (U.rankedDiagT A)
local notation "G" => functor U W d

lemma trial_map (x y : (P).cat) {n} (g : Fin n → ∀ i, (W i).arr (x.rep i) (y.rep i))
    (q : Fmt B (Fin n)) :
    R.stock.A.trial v (x := x) (y := y) (fun j => (Q).map (G x) (G y) (g j)) q =
    (Q).map (G (x ⊗ₒ (v) q.src)) (G (y ⊗ₒ (v) q.tgt))
      fun i => (W i).A.trial r (fun j => g j i) q := by
  unfold Active.trial
  rw [over_sum]
  apply Finset.sum_congr rfl
  intro j _
  change R.port.active.wr _ _ ≫ₐ R.stock.F.map (y ◁ₐ
    (P).map ((v) q.src) ((v) q.tgt) (fun _ => r.map (q.arr j))) = _
  rw [R.wr_map,← (P).map_whiskerLeft,R.map]
  exact ((Q).map_seq ..).symm

variable [Abel B] [Measured B]

lemma rote (h : ∀ i, (W i).A.Rote r) : R.stock.A.Rote v := by
  intro x n f
  choose g e using fun j => R.map_surjective (G x) (G x) (f j)
  rw [← funext e]
  have a := U.ranked_transfers _ (G x)
  have b (q : Fmt B (Fin n)) :
      Tendsto (fun i => (len _).rk ((W i).A.trial r (fun j => g j i) q)) U.f
        (𝓝 ((len _).rk (R.stock.A.trial v (fun j => (Q).map (G x) (G x) (g j)) q))) := by
    rw [R.trial_map]
    exact (U.ranked_transfers _).rk ..
  exact isClosed_closure.mem_of_tendsto
    (a.prodMk_nhds (a.prodMk_nhds (tendsto_pi_nhds.mpr b)))
    (.of_forall fun i => h i n (fun j => g j i))

end OAI.NumberTheory.Langlands.Stock.Step
