module

public import OAI.NumberTheory.Langlands.ULPlan.Fun
public import OAI.NumberTheory.Langlands.ULPlan.Tensor

/-! # Tensor versions of `into`, `desc`, `send` -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v w z

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable {J : Type w} {V : UFrame J} {D : J → Ac.{z}} [∀ j, Abel (D j)]
variable (P : ULPlan U C)
variable [Serre.Available.{max u v}]
variable {A : Ac}

theorem iso_hom (X Y : P.cat) (e : ∀ i, IsoA (X.rep i) (Y.rep i)) :
    (P.iso X Y e).hom = P.map X Y (fun i => (e i).hom) := rfl

section

variable [∀ i, SemTensor (C i)] [P.full.MulClosed] [P.Monoidal] [SemTensor A]

@[instance_reducible]
def intoST (F : ∀ i, STFun A (C i)) (ok : ∀ X, P.ok (fun i => F i X)) :
    STFun A P.cat where
  toAF := P.into (fun i => (F i).toAF) ok
  mul X Y := P.iso _ _ fun i => (F i).mul X Y
  mul_nat f g := by
    simp only [iso_hom, into_map, ← map_tensor, ← map_seq]
    exact P.map_congr _ _ fun i => (F i).mul_nat f g
  assoc X Y Z := by
    simp only [iso_hom, into_map]
    rw [← map_whiskerLeft, ← map_whiskerRight, ← map_tAssoc_hom]
    simp only [← map_seq]
    exact P.map_congr _ _ fun i => (F i).assoc X Y Z
  braid X Y := by
    simp only [iso_hom, into_map]
    rw [← map_tBraid_hom, ← map_seq, ← map_seq]
    exact P.map_congr _ _ fun i => (F i).braid X Y

@[instance_reducible]
def descST (G : STFun P.Seq A) (h : G.toAF.Inverts P.negligible.Weak) :
    STFun P.cat A :=
  P.quo.descST P.monoidal G h

variable (Q : ULPlan V D)
variable [Serre.Available.{max w z}]
variable [∀ j, SemTensor (D j)] [Q.full.MulClosed] [Q.Monoidal]

@[instance_reducible]
def sendST (F : ∀ j, STFun P.Seq (D j)) (h : P.Pass Q (fun j => (F j).toAF)) :
    STFun P.cat Q.cat :=
  P.descST (Q.intoST F h.ok) h.inverts

end

variable [∀ i, Tensor (C i)] [P.full.MulClosed] [P.full.UnitClosed] [P.Monoidal] [Tensor A]

@[instance_reducible]
def intoT (F : ∀ i, TFun A (C i)) (ok : ∀ X, P.ok (fun i => F i X)) :
    TFun A P.cat where
  toSTFun := P.intoST (fun i => (F i).toSTFun) ok
  unit := P.iso _ _ fun i => (F i).unit
  lunit X := by
    simp only [intoST, into_map, iso_hom]
    rw [← map_whiskerRight, ← map_tLUnit_hom, ← map_seq, ← map_seq]
    exact P.map_congr _ _ fun i => (F i).lunit X
  runit X := by
    simp only [intoST, into_map, iso_hom]
    rw [← map_whiskerLeft, ← map_tRUnit_hom, ← map_seq, ← map_seq]
    exact P.map_congr _ _ fun i => (F i).runit X

@[instance_reducible]
def descT (G : TFun P.Seq A) (h : G.toAF.Inverts P.negligible.Weak) :
    TFun P.cat A :=
  P.quo.descT P.monoidal G h

variable (Q : ULPlan V D)
variable [Serre.Available.{max w z}]
variable [∀ j, Tensor (D j)] [Q.full.MulClosed] [Q.full.UnitClosed] [Q.Monoidal]

@[instance_reducible]
def sendT (F : ∀ j, TFun P.Seq (D j)) (h : P.Pass Q (fun j => (F j).toAF)) :
    TFun P.cat Q.cat :=
  P.descT (Q.intoT F h.ok) h.inverts

end OAI.NumberTheory.Langlands.ULPlan
