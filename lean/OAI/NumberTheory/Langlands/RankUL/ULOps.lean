module

public import OAI.NumberTheory.Langlands.RankUL
public import OAI.NumberTheory.Langlands.RawPP.PPOps
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankUL

variable {C : Ac} {I : Type*} {U : UFrame I} {S : I → RawPP C}
  {L : ∀ i, (S i).Length ℝ} {T : RankPP C ℝ}
  (Q : RankUL U L T) {a b c : C}

@[simp] theorem cls_prod (p : ∀ i, (S i).pred a) (q : ∀ i, (S i).pred b) :
    Q.cls (fun i => (S i).prod (p i) (q i)) = T.prod (Q.cls p) (Q.cls q) := by
  simp [RawPP.prod]

@[simp] theorem cls_graph (u : Mor a b) :
    Q.cls (fun i => (S i).graph u) = T.graph u := by
  simp [RawPP.graph]

@[simp] theorem cls_seq (r : ∀ i, (S i).pred (bip a b)) (t : ∀ i, (S i).pred (bip b c)) :
    Q.cls (fun i => (S i).seq (r i) (t i)) = T.seq (Q.cls r) (Q.cls t) := by
  simp [RawPP.seq]

@[simp] theorem cls_rev (r : ∀ i, (S i).pred (bip a b)) :
    Q.cls (fun i => (S i).rev (r i)) = T.rev (Q.cls r) := by
  simp [RawPP.rev]

@[simp] theorem cls_image (r : ∀ i, (S i).pred (bip a b)) (p : ∀ i, (S i).pred a) :
    Q.cls (fun i => (S i).image (r i) (p i)) = T.image (Q.cls r) (Q.cls p) := by
  simp [RawPP.image]

@[simp] theorem cls_dom (r : ∀ i, (S i).pred (bip a b)) :
    Q.cls (fun i => (S i).dom (r i)) = T.dom (Q.cls r) := by
  simp [RawPP.dom]

@[simp] theorem cls_ran (r : ∀ i, (S i).pred (bip a b)) :
    Q.cls (fun i => (S i).ran (r i)) = T.ran (Q.cls r) := by
  simp [RawPP.ran]

@[simp] theorem cls_ker (r : ∀ i, (S i).pred (bip a b)) :
    Q.cls (fun i => (S i).ker (r i)) = T.ker (Q.cls r) := by
  simp [RawPP.ker]

@[simp] theorem cls_mulVal (r : ∀ i, (S i).pred (bip a b)) :
    Q.cls (fun i => (S i).mulVal (r i)) = T.mulVal (Q.cls r) := by
  simp [RawPP.mulVal]


theorem cls_finset_sup {J : Type*} (s : Finset J) (p : J → ∀ i, (S i).pred a) :
    Q.cls (fun i => s.sup fun j => p j i) = s.sup fun j => Q.cls (p j) := by
  classical
  induction s using Finset.induction_on <;> simp_all

theorem cls_finset_inf {J : Type*} (s : Finset J) (p : J → ∀ i, (S i).pred a) :
    Q.cls (fun i => s.inf fun j => p j i) = s.inf fun j => Q.cls (p j) := by
  classical
  induction s using Finset.induction_on <;> simp_all

end OAI.NumberTheory.Langlands.RankUL
