module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Binding.RankVia
public import OAI.NumberTheory.Langlands.UFrame.Moves

/-! # Cart compatible with rank year passives -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Cart

variable {I : Type} {B : I → Bench} {A N : Ac.{0}} [Abel N] [Measured N] [Tensor A]
    {W : ∀ i, Stock A (B i).S} (k : Cart B N) (l : Binding B W) (r : AF N A)

def Aligned : Prop :=
  ∀ i, Nonempty (AI r ((k.take i).seq (l.year i).t.toAF))

variable {k l r} [Abel A] [Measured A] (h : k.Aligned l r)
  (d : ∀ i, (W i).F.Scales 1)
include h d

lemma Aligned.length (i : I) (x) : len A (r x) = len N x :=
  ((len A).iso ((h i).some.app x)).trans
    (((l.fits i).weight (d i) (k.take i x)).trans (k.weight i x))

variable (U : UFrame I) [TensorMeasured A] [Serre.Available.{0}]
local notation "P" => U.ranked (fun _ => A)

lemma Aligned.send :
    Nonempty (AI (r.seq (U.rankedDiag A)) ((k.send U).seq (l.via U d).toAF)) := by
  let F := r.seq (U.rankedDiag A)
  let G := (k.send U).seq (l.via U d).toAF
  refine ⟨fun x => (P).iso _ _ (fun i => (h i).some.app _), ?_⟩
  intro x y f
  open scoped Ac in
    change (P).map (F x) (F y) _ ≫ₐ (P).map _ (G y) _ =
      (P).map _ (G x) _ ≫ₐ (P).map _ _ _
  rw [← (P).map_seq, ← (P).map_seq]
  exact (P).map_congr _ _ fun i => (h i).some.natural f

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Cart
