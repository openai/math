/- Changed for OAI.NumberTheory.EllipticRank: internal iteration. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Opack
public import OAI.NumberTheory.RankCircuits.Dynamo.ZoomGate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Igneous ScaleSeq
set_option synthInstance.maxSize 4096

theorem induct (P : ℕˢ → Prop) (l : ∃ q : IPred ℕˢ, ∀ i, P i ↔ i ∈ q) (z : P 0)
    (step : ∀ i, P i → P (i+1)) : ∀ i, P i := by
  obtain ⟨q,h⟩ := l
  simp only [h] at z step ⊢
  standardize with z step
  intro i
  induction i with
  | zero => exact z
  | succ i ih => exact step i ih

section
variable {A : Obj.{0}}

@[internal] def unroll (x : A) (f : ℕˢ ⟶ᵢ A ⟶ᵢ A) (n : ℕˢ) : A :=
  ★(Nat.rec (motive := fun _ => A) x f n)

end

abbrev TemplateT := fixed Spec.Term

/-- Balanced average of prediction midpoints over a dyadic interval. -/
@[internal] def tree (K : ℕˢ) (x : Template) (d r : ℕˢ) : Template :=
  unroll (A:= ℕˢ ⟶ᵢ TemplateT)
    (opack fun r => blend (1/2) x (pred K r x))
    (opack fun d => opack fun y => opack fun r => blend (1/2) (y r) (y (r + 2^d)))
    d r

theorem tree_zero (K x r) :
    tree K x 0 r = blend (1/2) x (pred K r x) := by
  standardize; rfl

theorem tree_succ (K x d r) :
    tree K x (d+1) r = blend (1/2) (tree K x d r) (tree K x d (r + 2^d)) := by
  standardize; rfl

theorem Ready.tree {n x} (h : Ready n x) {K} (s : Size K) :
    ∀ d r, Ready (n+2+d) (Zoom.tree K x d r) := by
  apply induct
  · standardize; exact ⟨_,fun _ => Iff.rfl⟩
  · intro r
    rw [tree_zero]
    exact ((h.mono (show n ≤ n+1 by xrtrop +cash)).blend
      (h.pred s r) (by trop)).mono (by xrtrop +cash)
  intro d ih r
  rw [tree_succ]
  exact ((ih r).blend (ih _) (by trop)).mono (by xrtrop +cash)


@[internal] def predict (i : ℕˢ) (x : Template) := tree (len i) x (height i) 0

/-- Inner iterations at round i, recentered towards x. -/
@[internal] def tries (i : ℕˢ) (x : Template) (k : ℕˢ) : Template :=
  unroll x (opack fun _ => opack fun y => blend damp (predict i y) x) k

@[trop_unfold] def block : ℝˢ := U ^ 890
@[internal] def seed := Template.leaf.shift (-2*block)

/-- Main recurrence of templates. -/
@[internal] def shape (n : ℕˢ) : Template := unroll seed (opack fun i => opack fun x => tries (i+1) x iters) n

/-- Final oscillator template. -/
def final := arc 2 1 (shape rounds)

theorem tries_zero (i x) : tries i x 0 = x := by standardize; rfl
theorem tries_succ (i x k) :
    tries i x (k+1) = blend damp (predict i (tries i x k)) x :=
  by standardize; rfl
theorem shape_zero : shape 0 = seed := by standardize; rfl
theorem shape_succ (i) :
    shape (i+1) = tries (i+1) (shape i) iters :=
  by standardize; rfl

@[trop_unfold] abbrev hop : ℕˢ := 30000 * Qbits 0

theorem Ready.tries {n x} (h : Ready n x) (i) :
    ∀ k, Ready (n+k*hop) (Zoom.tries i x k) := by
  apply induct
  · standardize; exact ⟨_,fun _ => Iff.rfl⟩
  · rwa [tries_zero,zero_mul,add_zero]
  intro k ih
  rw [tries_succ,predict]
  exact ((ih.tree (len_bounds i) (height i) 0).blend
    (h.mono (by xrtrop +cash)) damp_ok).mono (by xrtrop +cash)

theorem seed_ready : Ready 0 seed :=
  Template.OK.shift (Template.leaf_ok (C:=0) le_rfl) (by xrtrop +cash)

theorem shape_ready : ∀ i, Ready (i*iters*hop) (shape i) := by
  apply induct
  · standardize; exact ⟨_,fun _ => Iff.rfl⟩
  · simpa only [zero_mul,shape_zero] using seed_ready
  intro i ih
  rw [shape_succ]
  exact (ih.tries _ _).mono (by xrtrop +cash)

theorem final_good : final.Good :=
  ((shape_ready rounds).arc ⟨le_rfl,spanMax_lb⟩ (by xrtrop +cash)).good (by xrtrop +cash)

end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
