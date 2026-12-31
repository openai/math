module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Binding
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.ULPlan.TensorFun

/-! # Thread → passive category in the rank setting -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Binding
open Filter Thread
open scoped Ac Topology

variable {I : Type} (U : UFrame I) {B : I → Bench}
  {A : Ac.{0}} [Tensor A]
  {W : ∀ i, Stock A (B i).S} (l : Binding B W)

def atYear (i : I) : TFun (thread U B) A where
  toAF := (fiber U B i).toAF.seq (l.year i).t.toAF
  mul _ _ := (l.year i).t.mul _ _
  mul_nat _ _ := (l.year i).t.mul_nat _ _
  assoc _ _ _ := (l.year i).t.assoc _ _ _
  braid _ _ := (l.year i).t.braid _ _
  unit := (l.year i).t.unit
  lunit _ := (l.year i).t.lunit _
  runit _ := (l.year i).t.runit _

variable [Abel A] [Measured A] (d : ∀ i, (W i).F.Scales 1)
local notation "Q" => U.ranked (fun _ => A)
include d

lemma tends (x : thread U B) :
    Tendsto (fun i => len A (l.atYear U i x)) U.f (𝓝 (wt x)) :=
  (Thread.tendsto x).congr fun i => ((l.fits i).weight (d i) _).symm

variable [TensorMeasured A] [Serre.Available.{0}]

@[instance_reducible]
def via : TFun (thread U B) (Q).cat :=
  (Q).intoT (l.atYear U) fun x =>
    ⟨_,(l.tends U d x).eventually_le_const (lt_add_one _)⟩

lemma length (x) : len _ (l.via U d x) = wt x :=
  tendsto_nhds_unique (U.ranked_transfers _ (l.via U d x)) (l.tends U d x)

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Binding
