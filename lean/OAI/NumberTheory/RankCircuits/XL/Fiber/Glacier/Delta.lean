module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Branches
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)
open Filter
open scoped Topology

/-!
## Rectangle reads

A function on graph vectors and pairs of lines, additive along lines
and linear on vectors. Later we impose some equivariance relations.
We need identities specializing to the standard pair of lines, i.e.
the edge given by the identity and turn matrices.
-/

variable {q : Primes}
variable {W A : Type*} [AddCommGroup W] [AddCommGroup A]

structure Rectangle (J : AddSubgroup W) (D : W → Gq q → Gq q → A) : Prop where
  add {v w} : v ∈ J → w ∈ J → ∀ x y, D (v+w) x y = D v x y + D w x y
  chain {w} : w ∈ J → ∀ x y z, D w x y + D w y z = D w x z
  line {w} : w ∈ J → ∀ x y, (x⁻¹ * y).c = 0 → D w x y = 0

namespace Rectangle

variable {J : AddSubgroup W} {D : W → Gq q → Gq q → A}
variable (h : Rectangle J D) {v w : W}
include h

lemma zero (x y) : D 0 x y = 0 :=
  by simpa using (h.add J.zero_mem J.zero_mem x y).symm

lemma neg (hw : w ∈ J) (x y) : D (-w) x y = -D w x y := by
  rw [eq_neg_iff_add_eq_zero, ← h.add (J.neg_mem hw) hw, neg_add_cancel, h.zero]

lemma sub (hv : v ∈ J) (hw : w ∈ J) (x y) :
    D (v-w) x y = D v x y - D w x y := by
  rw [sub_eq_add_neg, h.add hv (J.neg_mem hw), h.neg hw, ← sub_eq_add_neg]

lemma nsmul (hw : w ∈ J) (n : ℕ) (x y) :
    D (n • w) x y = n • D w x y := by
  induction n with
  | zero => rw [zero_smul, zero_smul, h.zero]
  | succ n ih => rw [succ_nsmul, h.add (J.nsmul_mem hw _) hw, ih, ← succ_nsmul]

lemma rewrite_edge (hw : w ∈ J) {x y x' y'}
    (hx : Agree x x') (hy : Agree y y') :
    D w x y = D w x' y' := by
  have e := h.chain hw x y y'
  rw [h.line hw _ _ hy, add_zero] at e
  rw [e, ← h.chain hw x x' y', h.line hw _ _ hx, zero_add]

lemma diagonal (hw : w ∈ J) (t : ℚ_[q]ˣ) :
    D w (diagA t * 1) (diagA t * turn) = D w 1 turn :=
  h.rewrite_edge hw (by rw [agree_iff]; simp) (by rw [agree_iff]; simp)

lemma reverse (hw : w ∈ J) :
    D w (turn⁻¹ * 1) (turn⁻¹ * turn) = -D w 1 turn := by
  rw [mul_one, inv_mul_cancel, eq_neg_iff_add_eq_zero, h.chain hw]
  exact h.line hw _ _ (by simp)

lemma subdivide (hw : w ∈ J) (x y : ℚ_[q]) (e : x * y = 1) :
    D w ((upper x)⁻¹ * 1) ((upper x)⁻¹ * turn) +
    D w ((lower y)⁻¹ * 1) ((lower y)⁻¹ * turn) = D w 1 turn := by
  let k := (lower y)⁻¹ * 1
  rw [← h.chain hw 1 k turn]
  refine congrArg₂ _ (h.rewrite_edge hw ?_ ?_) (h.rewrite_edge hw (Agree.refl _) ?_)
  all_goals rw [agree_iff]; simp [k, inv_a, inv_b, inv_c, inv_d, e]

lemma detect (hw : w ∈ J)
    (test : ∀ k : Kq q, k.det = 1 →
      D w ((kin q k)⁻¹ * 1) ((kin q k)⁻¹ * turn) = 0)
    (x y) :
    D w x y = 0 :=
  edge_detect (D w) (h.chain hw) (h.line hw)
    (fun k hk => by simpa using test k⁻¹ (by simp [hk])) x y
