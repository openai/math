module

public import OAI.NumberTheory.Langlands.LatticeModifications.PanelPair
public import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.Integrate

/-! # Hyperplane mass on rank-one towers -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.chain
open _root_.CategoryTheory AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]
    [ChowBM k] [Biv (Space k)] [Orientation k]
    (w : List (Step n E)) (s : Step n E)

def H (i : Fin w.length) : A (chain p k w) :=
  A.pull (edge p k w i) (chern (panel.quotient ..) 1)

def brick : A (chain p k w) :=
  ∏ i, H p k w i ^ (w.get i).dim

@[simp] lemma brick_nil : brick p k ([] : List (Step n E)) = 1 := by simp [brick]

omit [Finite E] [ChowBM k] [Biv (Space k)] [Orientation k] in
lemma edge_cons_zero :
    edge p k (s::w) ⟨0,by simp⟩ = left p k [s] w := by
  apply hom_ext_of_le
  rintro (_|_|i) hi
  · rfl
  · rfl
  · simp at hi

omit [Finite E] [ChowBM k] [Biv (Space k)] [Orientation k] in
lemma edge_cons_succ (i : Fin w.length) :
    edge p k (s::w) i.succ = right p k [s] w ≫ edge p k w i := by
  apply hom_ext_of_le
  rintro (_|_|j) hi
  · change vertex p k _ (i.val+1) = vertex p k _ (1+i.val)
    rw [Nat.add_comm]
  · change vertex p k _ (i.val+1+1) = vertex p k _ (1+(i.val+1))
    rw [Nat.add_comm]
  · simp at hi

lemma brick_cons :
    brick p k (s::w) =
      A.pull (left p k [s] w) (chern (panel.quotient ..) 1 ^ s.dim) *
      A.pull (right p k [s] w) (brick p k w) := by
  unfold brick H
  erw [Fin.prod_univ_succ, map_pow,map_prod]
  refine congrArg₂ (·*·) ?_ ?_
  · erw [edge_cons_zero]; rfl
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    erw [edge_cons_succ, map_pow, A.pull_comp]; rfl

section
variable [ChernAPI k]

lemma H_degree (i : Fin w.length) : (H p k w i).HasDegree 1 :=
  (chern_degree (panel.quotient_rank ..).isBundle 1).pull _

lemma brick_degree : (brick p k w).HasDegree (wordDim w) := by
  induction w with
  | nil => rw [brick_nil,wordDim_nil,Nat.cast_zero]; exact Op.HasDegree.one _
  | cons s w ih =>
    rw [brick_cons, wordDim_cons,Nat.cast_add]
    refine (Op.HasDegree.pull ?_ (left p k [s] w)).mul (ih.pull (right p k [s] w))
    simpa only [Nat.cast_one,mul_one] using (chern_degree (panel.quotient_rank p k s).isBundle 1).pow s.dim
end

variable [ChainOrientation p k n E]

variable (n E) in
class BrickMass : Prop where
  step (s : Step n E) (h : s.rank = 1) :
    (ChainOrientation.step s).integral (chern (panel.quotient p k s) 1 ^ s.dim) = 1

lemma brick_mass [BrickMass p k n E] [ChainOrientationLaws p k n E]
    (h : ∀ s ∈ w, s.rank = 1) :
    (orient p k w).integral (brick p k w) = 1 := by
  induction w with
  | nil => rw [orient_nil,brick_nil,BEquiv.integral_one]
  | cons s w ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have hp := src_proper p k w
    have hb := hp.base (isPullback p k [s] w).flip
    erw [orient_cons, Op.integral_thenAs _ _ (ChainOrientationLaws.proper _) hb, brick_cons,
      Op.integral_pull_mul _ hb, ← Op.pull_integral _ hp, ih h.2,map_one,mul_one]
    exact BrickMass.step s h.1

end OAI.NumberTheory.Langlands.LatticeModifications.chain

