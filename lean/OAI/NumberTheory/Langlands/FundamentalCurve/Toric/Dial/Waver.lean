module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Decode
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial.Lever
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSMove

import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.CabCut

/-!
# Distance cost of turning
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}

namespace Dial
variable (d : Dial T G U W)

variable (p : Leaf T A X) (t : A → G)

/-- Fixed in place when turning. -/
def Still (Q : BS X) :=
  ∀ t : A → G, (Q ⊗ₛ 0).mv (d.lever p t) = Q ⊗ₛ 0

variable {d p}

lemma Still.add {Q P} (h : d.Still p Q) (k : d.Still p P) : d.Still p (Q+P) := by
  intro t
  rw [← add_zero (0 : BS W), add_tensor, mv_add, h, k]

lemma Still.scale {Q} (h : d.Still p Q) (a) : d.Still p (Q.scale a) := by
  intro t
  rw [← zero_scale (A := W) a, ← tensor_scale, mv_scale, h]

variable (d p)

lemma still_scan (i : Ink T) [i.Good]
    [Finite A] [Nonempty A] [Finite B] [Nonempty B] (g : A → B) (l : Pen) :
    d.Still p (i.scan p g l) := by
  intro t
  exact d.scan_fixed ..

def waver (F : BS W) (Q : BS X) (s : A → G) :=
  (Q ⊗ₛ F).d₁ (d.tug F p s Q)

variable (F : BS W) (Q P : BS X)

lemma waver_move :
    d.waver p F Q t ≤ d.waver p F P t + 2 * Q.d₁ P := by
  rw [← d₁_tensor_left Q P F]
  exact movement_le ..

lemma waver_scale {a : ℝ} (ha : 0 ≤ a) :
    d.waver p (F.scale a) (Q.scale a) t = a * d.waver p F Q t := by
  unfold waver tug
  rw [← tensor_scale, mv_scale, d₁_scale _ _ ha]

lemma waver_div (s : A → G) :
    (d.tug F p t Q).d₁ (d.tug F p s Q) =
      d.waver p F Q (fun x => s x * (t x)⁻¹) := by
  unfold waver tug
  rw [← d₁_mv _ _ (d.lever p t).symm, mv_symm, lever_mul, lever_inv, mv_seq]

lemma waver_mul (s : A → G) :
    d.waver p F Q (fun x => t x * s x) ≤ d.waver p F Q t + d.waver p F Q s := by
  unfold waver tug
  rw [lever_mul, mv_seq, add_comm, ← d₁_mv _ ((Q ⊗ₛ F).mv (d.lever p t)) (d.lever p s)]
  exact d₁_triangle ..

lemma waver_add (h : d.Still p P) :
    d.waver p F (Q+P) t ≤ d.waver p F Q t := by
  unfold waver tug
  conv_lhs => rw [← add_zero F, add_tensor, mv_add, h]
  exact d₁_add ..

lemma tug_zero_ind (x : W.Cut) :
    d.tug (ind x) p t 0 = ind (d.swipe x p t) := by
  rw [tug, ind_left, mv_ind]
  rfl

lemma tug_ind (h : d.Still p Q) (x : W.Cut) (a : ℝ) :
    d.tug ((ind x).scale a) p t Q =
      Q ⊗ₛ 0 + (ind (d.swipe x p t)).scale a := by
  rw [← tug_zero_ind, tug, tug, tensor_split Q, mv_add, h,
    ← mv_scale, tensor_scale, zero_scale]

lemma tug_ind_left (q : Leaf T B Y) (x : W.Cut) (s : B → G) :
    (d.tug (ind x) (p ⊗ₚ q) (fun ab => s ab.2) (Q ⊗ₛ 0)).mv (assoc ..) =
      Q ⊗ₛ ind (d.swipe x q s) := by
  rw [← tug_zero_ind]
  have e :
      d.lever (p ⊗ₚ q) (fun ab => s ab.2) ≫ᵢ assoc .. =
        assoc .. ≫ᵢ (d.lever q s).before X := by
    unfold lever
    spell ((p ⊗ₚ q) ⊗ₚ d.leaf)
    intro z; rfl
  rw [tug, tug, ← mv_seq, e, mv_seq, mv_assoc, mv_before]

end Dial
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
