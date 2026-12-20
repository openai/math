module

public import OAI.NumberTheory.RankCircuits.QPrice
import OAI.Algebra.Order.MultiplicationBounds

/-!
# Two-by-two tensors with a cut

Price estimate for a cut and insertion into a leg. Adapting the
`OAI.NumberTheory.Transcendence/Tensor/WireGeometry/Crossing` method.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor

abbrev vol (X : Type) : ℝ := log (Nat.card X)

abbrev Quad (X Y : Type) := (X × X) × (Y × Y)

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
variable {X Y R I : Type}

def flipY (q : Quad X Y) : Quad X Y := (q.1,q.2.swap)

structure Cut (v : AbsoluteValue K ℝ) (X Y R : Type) where
  left : X → Y → R → K
  right : X → Y → R → K
  vle_left : ∀ i s r, v (left i s r) ≤ 1
  vle_right : ∀ i s r, v (right i s r) ≤ 1

def Cut.eval [Fintype R] (f : Cut v X Y R) (q : Quad X Y) : K :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r

def charge (d : S → S → ℝ) (x y z w a b : S) (t u s : ℝ) : ℝ :=
  t * (d x a + d y b) + u * (d z a + d w b) + s * d a b

variable (p : QPrice S v na k)
variable [Fintype X] [Fintype Y]

section estimate
variable [Fintype R] [Nonempty X] [Nonempty Y] [Nonempty R]

lemma estimate (f : Cut v X Y R) (x y z w a b : S) :
    p.val ((Layout.wire x y X).prod (Layout.wire z w Y)) f.eval ≤
      ↑(charge p.dist x y z w a b (vol X) (vol Y) (vol R)) := by
  classical
  rw [charge, mul_comm (vol X), mul_comm (vol Y), mul_comm (vol R),
      add_mul, add_mul]
  unfold vol
  simp only [WithBot.coe_add, ← p.val_wire, ← p.val_tmul]
  let A := X × Y × R
  refine p.val_le_of_pull_contract (Layout.wire a b A)
    (fun (q,s,t) =>
      ((((q.1.1,s.1),(q.1.2,t.1)),((q.2.1,s.2.1),(q.2.2,t.2.1))),s.2.2,t.2.2))
    (fun h => f.left h.2.1.1 h.2.1.2.1 h.2.1.2.2 * f.right h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    (fun _ _ _ h => ⟨⟨⟨⟨h.1.1.1, fun e => congrArg Prod.fst (h.2.1 e)⟩,
      h.1.1.2, fun e => congrArg Prod.fst (h.2.2 e)⟩,
      ⟨h.1.2.1, fun e => congrArg (fun s:A => s.2.1) (h.2.1 e)⟩,
      h.1.2.2, fun e => congrArg (fun s:A => s.2.1) (h.2.2 e)⟩,
      fun e => congrArg (fun s:A => s.2.2) (h.2.1 e),
      fun e => congrArg (fun s:A => s.2.2) (h.2.2 e)⟩)
    ?_ ?_ ?_ ?_
  · refine Function.LeftInverse.injective (g := fun ((((i,r),(j,s)), (k,t), (l,u)), α, β) =>
        (((i,j),(k,l)), (r,t,α), s,u,β)) (fun _ => rfl)
  · refine Layout.Pure.mul (Layout.At.pure (s:=a) ?_) (Layout.At.pure (s:=b) ?_)
    · intro _ _ e; dsimp only; rw [e.2.1 rfl]
    · intro _ _ e; dsimp only; rw [e.2.2 rfl]
  · intro i; rw [map_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (f.vle_left ..) (v.nonneg _) (f.vle_right ..)
  · intro q
    simp [A, Fintype.sum_prod_type, wire, Cut.eval, Finset.sum_ite_irrel]

lemma estimate_flip (f : Cut v X Y R) (x y z w a b : S) :
    p.val ((Layout.wire x y X).prod (Layout.wire z w Y)) (f.eval ∘ flipY) ≤
      ↑(charge p.dist x y w z a b (vol X) (vol Y) (vol R)) := by
  refine le_trans ?_ (estimate p f x y w z a b)
  exact p.val_pull_le _ (f:=flipY) (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩)
    (Function.LeftInverse.injective (g:=flipY) (fun _ => rfl))

end estimate

omit [Fintype Y] in
/-- Splice four-terminal tensor V into a leg of type X, yielding a tensor
with that external leg still and two new legs of type Y. -/
def join (T : X × I → K) (V : Quad X Y → K)
    (r : (X × I) × Y × Y) : K :=
  ∑ j, T (j,r.1.2) * V ((r.1.1,j),r.2)

omit [Fintype Y] in
lemma join_add {V V' : Quad X Y → K} (T : X × I → K)
    (h : V + V' = tmul (wire X K) (wire Y K)) :
    join T V + join T V' = tmul T (wire Y K) := by
  classical
  funext r
  simp only [Pi.add_apply, join, ← Finset.sum_add_distrib, ← mul_add]
  simp only [← Pi.add_apply, h]
  simp [wire]

lemma val_join [Finite I] (L : Layout S I) (T : X × I → K)
    (V : Quad X Y → K) (x y z w : S) :
    p.val (((Layout.atom x X).prod L).prod (Layout.wire z w Y)) (join T V) ≤
      p.val ((Layout.atom y X).prod L) T +
      p.val ((Layout.wire x y X).prod (Layout.wire z w Y)) V := by
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract (Layout.atom y X)
    (fun (r,j) => ((j,r.1.2),(r.1.1,j),r.2)) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2,h.1.1.2⟩,⟨h.1.1.1,h.2⟩,h.1.2⟩)
    (Function.LeftInverse.injective (g:=fun ((j,i),(k,_),s) => (((k,i),s),j)) (fun _ => rfl))
    (Layout.pure_const ..) (by simp) (by simp [join])

end OAI.NumberTheory.RankCircuits.Geo
