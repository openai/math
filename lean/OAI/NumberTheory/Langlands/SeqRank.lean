module

public import OAI.NumberTheory.Langlands.UFrame.SeqCat
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.RankLimit
public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

noncomputable section

/-!
# Rank limits of cuts from exact functors on the sequence category
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type*} {U : UFrame I}

namespace RankLimit

variable {L : I → Type*} {c : I → ℝ} {M : Type*} {N : Type*}
  [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
  [Lattice M] [BoundedOrder M] [Ranked M] [Lattice N] [BoundedOrder N] [Ranked N]

def viaIso (f : RankLimit U L c M) (e : M ≃o N) (he : ∀ y, rk (e y) = rk y) :
    RankLimit U L c N where
  toFun x := e (f x)
  map_sup' := by simp
  map_inf' := by simp
  map_top' := by simp
  map_bot' := by simp
  nonneg := f.nonneg
  tendsto_rk' x := by
    rw [he]
    exact f.tendsto_rk x

variable {C : Ac} [Abel C] [Measured C] {X Y : C}

def isoPush (f : RankLimit U L c (Sb X)) (e : IsoA X Y) : RankLimit U L c (Sb Y) :=
  f.viaIso e.sub ((len C).sb_push_monic e.hom_monic)

def isoPull (f : RankLimit U L c (Sb X)) (e : IsoA Y X) : RankLimit U L c (Sb Y) :=
  f.viaIso e.sub.symm fun y => by
    change rk (e.hom.pull y) = _
    rw [e.pull_eq_push]
    exact (len C).sb_push_monic e.symm.hom_monic _

end RankLimit

namespace UFrame

variable {C : I → Ac} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  {D : Ac} [Abel D] [Measured D]
  (g : AF (U.SeqCat C) D) (ex : g.Exact)
  (rkG : ∀ X, Tendsto (fun i => len (C i) (X.1 i)) U.f (𝓝 (len D (g X))))

include ex rkG

theorem tendsto_rk_sub_seqCut (X : U.SeqCat C) (x : ∀ i, Sb (X.1 i)) :
    Tendsto (fun i => rk (x i)) U.f (𝓝 (rk (g.sub (U.seqCut X x)))) := by
  let S := (U.ranked C).seqSub X x
  have eq : len D (g S.obj) = rk (g.sub (U.seqCut X x)) :=
    (len D).iso (ex.leftExact.objComp_isIso S).iso
  rw [← eq]
  refine (rkG S.obj).congr' (.of_forall fun i => ?_)
  have e := (((U.ranked C).eval_exact i).leftExact.objComp_isIso S).iso
  have e' := congrArg rk ((U.ranked C).eval_seqSub X x i)
  exact ((len _).iso e).trans e'

set_option backward.isDefEq.respectTransparency.types false in
def seqRankLimit (X : U.SeqCat C) : RankLimit U (fun i => Sb (X.1 i)) 1 (Sb (g X)) where
  toFun x := g.sub ((U.ranked C).seqSub X x)
  map_sup' x y := (congrArg g.sub (map_sup ((U.ranked C).seqSub X) x y)).trans (ex.sub_sup ..)
  map_inf' x y := (congrArg g.sub (map_inf ((U.ranked C).seqSub X) x y)).trans (ex.sub_inf ..)
  map_top' := by simp
  map_bot' := by simp
  nonneg := .of_forall fun _ => zero_le_one
  tendsto_rk' x := by
    simp only [Pi.one_apply, one_mul]
    exact tendsto_rk_sub_seqCut g ex rkG X x

end UFrame
end OAI.NumberTheory.Langlands

/-!
## Subobject operations in the bounded sequence category
-/

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac

variable {I : Type*} (U : UFrame I) {C : I → Ac} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  (X Y : U.SeqCat C)

theorem seqEval_exact (i : I) : (U.seqEval C i).Exact :=
  (U.ranked C).eval_exact i

theorem seqCut_ext {X : U.SeqCat C} {S T : Sb X}
    (h : ∀ i, (U.seqEval C i).sub S = (U.seqEval C i).sub T) : S = T :=
  (U.ranked C).seq_sb_ext h

@[simp] theorem sub_seqCut (S : ∀ i, Sb (X.1 i)) (i : I) :
    (U.seqEval C i).sub (U.seqCut X S) = S i :=
  (U.ranked C).eval_seqSub X S i

variable (f : ∀ i, Mor (X.1 i) (Y.1 i))

theorem seqCut_push (S : ∀ i, Sb (X.1 i)) :
    U.seqCut Y (fun i => (f i).push (S i)) =
      (U.seqMor X Y f).push (U.seqCut X S) := by
  refine U.seqCut_ext fun i => ?_
  rw [sub_seqCut, (U.seqEval_exact i).sub_push, sub_seqCut]
  rfl

theorem seqCut_pull (T : ∀ i, Sb (Y.1 i)) :
    U.seqCut X (fun i => (f i).pull (T i)) =
      (U.seqMor X Y f).pull (U.seqCut Y T) := by
  refine U.seqCut_ext fun i => ?_
  rw [sub_seqCut, (U.seqEval_exact i).sub_pull, sub_seqCut]
  rfl

theorem seqCut_range :
    U.seqCut Y (fun i => (f i).range) = (U.seqMor X Y f).range := by
  refine U.seqCut_ext fun i => ?_
  rw [sub_seqCut, (U.seqEval_exact i).sub_range]
  rfl

theorem seqCut_graph :
    U.seqCut (bip X Y) (fun i => (f i).graph) = (U.seqMor X Y f).graph := by
  rw [← bip.range_graph]
  have h := U.seqCut_range X (bip X Y) (fun i => bip.lift (aid _) (f i))
  simp_rw [bip.range_graph] at h
  exact h

theorem seqCut_prod (S : ∀ i, Sb (X.1 i)) (T : ∀ i, Sb (Y.1 i)) :
    U.seqCut (bip X Y) (fun i => (S i).prod (T i)) =
      (U.seqCut X S).prod (U.seqCut Y T) := by
  refine U.seqCut_ext fun i => ?_
  unfold Sb.prod
  have h := U.seqEval_exact (C := C) i
  rw [sub_seqCut, h.sub_inf, h.sub_pull, h.sub_pull, sub_seqCut, sub_seqCut]
  rfl

variable [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]

@[instance_reducible]
def seqEvalT (i : I) : TFun (U.SeqCat C) (C i) :=
  (U.seqSub C).inclT.seq (Ac.evalT C i)

theorem seqCut_tensor (S : ∀ i, Sb (X.1 i)) (T : ∀ i, Sb (Y.1 i)) :
    U.seqCut (X ⊗ₒ Y) (fun i => (S i).tensor (T i)) =
      (U.seqCut X S).tensor (U.seqCut Y T) := by
  refine U.seqCut_ext fun i => ?_
  rw [sub_seqCut]
  have e : ((U.seqEvalT i).mul X Y).hom = aid _ :=
    Mor.aid_seq _
  have h := (U.seqEvalT i).sub_tensor (U.seqEval_exact i).rightExact
    (U.seqCut X S) (U.seqCut Y T)
  rw [e,Mor.aid_push] at h
  apply Eq.trans _ h.symm
  exact congrArg₂ Sb.tensor (U.sub_seqCut X S i).symm (U.sub_seqCut Y T i).symm

end OAI.NumberTheory.Langlands.UFrame
