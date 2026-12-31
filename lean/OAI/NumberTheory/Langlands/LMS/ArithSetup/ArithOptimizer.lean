module

public import OAI.NumberTheory.Langlands.LMS.ArithProduct
import OAI.NumberTheory.Langlands.BTMetric
import Mathlib.Data.EReal.Operations

/-!
# Optimizers in arithmetic systems

Core of Paper 1 realization:En:min, the results needed for selection.
Here we isolate the formal properties of optimization used for the tensor
rule and for a uniform tail bound replacing full majorization.

* For the tensor rule the main input is that projecting onto products doesn't
  increase cost (handled separately).
* The tail bound only uses convex optimization and lattice inequalities.
  With bounded references, the minimizer stays bounded because clipping it
  cannot raise the height, and the saving of squared norm pays for a change
  in `J`, estimated via increasing differences. Then use Lipschitz dependence
  for unbounded references.

All systems in probability units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ArithSetup
open EN

variable {C : Ac} [Tensor C] [Rows C] {V : Type} (D : ArithSetup C V)
variable {A B : Row C}

abbrev obj (S : RefSpec V) (z : D.Refs S A) : D.G A → EReal :=
  EN.obj (D.cost S z)

abbrev charge (S : RefSpec V) (z : D.Refs S A) : D.G A → ℝ :=
  lossSum (D.sunMap A) S z

theorem obj_eq (S : RefSpec V) (z : D.Refs S A) (x : D.G A) :
    D.obj S z x = D.height x + ↑(dist x 0 ^ 2 / 2 - D.charge S z x : ℝ) := by
  rw [sub_eq_add_neg, add_comm (_ / 2), EReal.coe_add, EReal.coe_neg, ← add_assoc]
  rfl

/-- Product references. -/
def mul (S : RefSpec V) (z : D.Refs S A) (w : D.Refs S B) : D.Refs S (A * B) :=
  fun i => (D.system _).mul (z i) (w i)

def act (e : A.Iso B) (S : RefSpec V) (z : D.Refs S A) : D.Refs S B :=
  fun i => (D.system _).act e (z i)

structure Optimizer : Prop extends Good D where
  unique {A : Row C} : D.Neutral A → ∀ {S : RefSpec V}, S.Valid D.wt →
    ∀ (z : D.Refs S A) (x : D.G A),
      D.obj S z x ≤ D.obj S z (D.minimizer S z) → x = D.minimizer S z
  contraction {A : Row C} : D.Neutral A → ∀ {S : RefSpec V}, S.Valid D.wt →
    ∀ (z w : D.Refs S A),
      dist (D.minimizer S z) (D.minimizer S w) ≤ ∑ i, S.w i * dist (z i) (w i)
  productMetric : D.G.ProductMetric
  norm_act {A B : Row C} (e : A.Iso B) (x : D.G A) :
    dist (D.G.act e x) 0 = dist x 0
  J_act {A B : Row C} (e : A.Iso B) (p) (x : D.G A) (z : D.system p A) :
    (D.sunMap B p).J (D.G.act e x) ((D.system p).act e z) = (D.sunMap A p).J x z
  J_mul {A B : Row C} (p) (x : D.G A) (y : D.G B) (z : D.system p A) (w : D.system p B) :
    rk z = 0 → rk w = 0 →
    (D.sunMap _ p).J (D.G.mul x y) ((D.system p).mul z w) =
      (D.sunMap A p).J x z + (D.sunMap B p).J y w
  J_shift {A : Row C} (p) (x : D.G A) (z : D.system p A) (t : ℝ) :
    (D.sunMap A p).J (shift x t) z = (D.sunMap A p).J x z + t * rk z
  J_scalar {A : Row C} (p) (x : D.G A) (t : ℝ) :
    (D.sunMap A p).J x (shift 0 t) = t * rk x
  increasing_diff {A : Row C} (p) {x y : D.G A} {z w : D.system p A} :
    x ≤ y → z ≤ w →
    (D.sunMap A p).J y z - (D.sunMap A p).J x z ≤
      (D.sunMap A p).J y w - (D.sunMap A p).J x w

/-- Stability of height under clipping. -/
structure ClipStable : Prop where
  above {A : Row C} : D.Neutral A → ∀ (x : D.G A) t, D.height (x ⊓ shift 0 t) ≤ D.height x
  below {A : Row C} : D.Neutral A → ∀ (x : D.G A) t, D.height (x ⊔ shift 0 t) ≤ D.height x

/-- Projection doesn't raise cost for tensor references. -/
def Projects : Prop :=
  ∀ {A B : Row C}, D.Neutral A → D.Neutral B → ∀ {S : RefSpec V}, S.Valid D.wt →
  ∀ (z : D.Refs S A) (w : D.Refs S B) (x : D.G (A * B)),
    D.cost S (D.mul S z w) (geoProj (D.G.productSet A B) x) ≤ D.cost S (D.mul S z w) x

namespace Optimizer

variable {D} (h : Optimizer D)
variable {S : RefSpec V}

include h

theorem min (ha : D.Neutral A) (hs : S.Valid D.wt) (z : D.Refs S A) (x : D.G A) :
    D.obj S z (D.minimizer S z) ≤ D.obj S z x := by
  rcases le_total (D.obj S z x) (D.obj S z (D.minimizer S z)) with e|e
  · exact (congrArg _ (h.unique ha hs z x e)).ge
  · exact e

theorem charge_shift (z : D.Refs S A) (x : D.G A) (t : ℝ) :
    D.charge S z (shift x t) = D.charge S z x + t * ∑ i, S.w i * rk (z i) := by
  rw [Finset.mul_sum]
  simp only [charge, lossSum, h.J_shift, mul_add, Finset.sum_add_distrib,
    mul_left_comm t]

theorem rk_minimizer (ha : D.Neutral A) (hs : S.Valid D.wt) (z : D.Refs S A) :
    rk (D.minimizer S z) = ∑ i, S.w i * rk (z i) := by
  let x := D.minimizer S z
  let t := (∑ i, S.w i * rk (z i)) - rk x
  have e : shift x t = x := by
    apply h.unique ha hs
    change D.obj S z (shift x t) ≤ D.obj S z x
    rw [obj_eq, obj_eq, h.height_shift ha, h.charge_shift, BTMetric.dist_shift_left_sq,
      D.G.mass, D.G.rk_zero]
    apply add_le_add le_rfl (EReal.coe_le_coe_iff.mpr _)
    unfold t
    linear_combination sq_nonneg ((∑ i, S.w i * rk (z i)) - rk x) / 2
  have k := congrArg rk e
  rw [rk_shift, D.G.mass, one_mul] at k
  exact (by simpa [t] using k.symm)

theorem obj_act (ha : D.Neutral A) (hb : D.Neutral B) (e : A.Iso B)
    (z : D.Refs S A) (x : D.G A) :
    D.obj S (D.act e S z) (D.G.act e x) = D.obj S z x := by
  rw [obj_eq, obj_eq, h.height_act ha hb, h.norm_act]
  simp only [act, charge, lossSum, h.J_act]

theorem minimizer_act (ha : D.Neutral A) (hb : D.Neutral B) (e : A.Iso B)
    (hs : S.Valid D.wt) (z : D.Refs S A) :
    D.minimizer S (D.act e S z) = D.G.act e (D.minimizer S z) := by
  symm
  apply h.unique hb hs
  rw [h.obj_act ha hb]
  refine (h.min ha hs z (D.G.act e.symm (D.minimizer S (D.act e S z)))).trans ?_
  rw [← h.obj_act ha hb e, ← D.G.act_trans, Row.Iso.symm_trans_self, D.G.act_refl]

section

variable (ha : D.Neutral A) (hb : D.Neutral B)
  (z : D.Refs S A) (w : D.Refs S B)
  (hz : ∀ i, rk (z i) = 0) (hw : ∀ i, rk (w i) = 0)

include hz hw

theorem charge_mul (x : D.G A) (y : D.G B) :
    D.charge S (D.mul S z w) (D.G.mul x y) = D.charge S z x + D.charge S w y := by
  unfold charge lossSum mul
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.J_mul _ _ _ _ _ (hz i) (hw i), mul_add]

include ha hb

theorem obj_mul (x : D.G A) (y : D.G B) (hx : rk x = 0) :
    D.obj S (D.mul S z w) (D.G.mul x y) = D.obj S z x + D.obj S w y := by
  have e := h.productMetric.dist_sq x 0 y 0 hx (D.G.rk_zero _)
  rw [D.G.mul_zero_zero] at e
  rw [obj_eq, obj_eq, obj_eq, h.height_mul ha hb, e, h.charge_mul z w hz hw,
    add_div, add_sub_add_comm, EReal.coe_add, add_add_add_comm]

theorem minimizer_mul (hp : D.Projects) (hs : S.Valid D.wt) :
    D.minimizer S (D.mul S z w) =
      D.G.mul (D.minimizer S z) (D.minimizer S w) := by
  symm
  apply h.unique (h.neutral_mul ha hb) hs
  let x := D.minimizer S (D.mul S z w)
  let p := geoProj (D.G.productSet A B) x
  have hproj := h.productMetric.proj x
  have hnorm := hproj.dist_le (isGeoProj_self D.G.zero_mem_productSet)
  have e : D.obj S (D.mul S z w) p ≤ D.obj S (D.mul S z w) x :=
    add_le_add (hp ha hb hs z w x) (EReal.coe_le_coe_iff.mpr
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg hnorm _) zero_le_two))
  obtain ⟨a,b,h0,(hab : _ = p)⟩ := h.productMetric.normalize hproj.mem
  have hx : rk (D.minimizer S z) = 0 := by simp [h.rk_minimizer ha hs, hz]
  apply le_trans _ e
  rw [← hab, h.obj_mul ha hb z w hz hw _ _ hx, h.obj_mul ha hb z w hz hw _ _ h0]
  exact add_le_add (h.min ha hs z a) (h.min hb hs w b)

end

theorem charge_diff (hs : S.Valid D.wt) {x y : D.G A} (hxy : x ≤ y)
    {z w : D.Refs S A} (hz : ∀ i, z i ≤ w i) :
    D.charge S z y - D.charge S z x ≤ D.charge S w y - D.charge S w x := by
  unfold charge lossSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (h.increasing_diff _ hxy (hz i)) (hs.nonneg i)

theorem charge_scalar (x : D.G A) (s : ℝ) :
    D.charge S (fun _ => shift 0 s) x = (s * ∑ i, S.w i) * rk x := by
  simp only [charge, lossSum, h.J_scalar, ← Finset.sum_mul]
  ring

omit h in
theorem obj_le (z : D.Refs S A) (x y : D.G A) (t : ℝ)
    (hc : D.charge S z y - D.charge S z x ≤ t * rk y - t * rk x)
    (hh : D.height x ≤ D.height y)
    (hd : dist x (shift 0 t) ≤ dist y (shift 0 t)) :
    D.obj S z x ≤ D.obj S z y := by
  rw [obj_eq, obj_eq]
  apply add_le_add hh (EReal.coe_le_coe_iff.mpr _)
  have e := pow_le_pow_left₀ dist_nonneg hd 2
  rw [BTMetric.dist_shift_right_sq, BTMetric.dist_shift_right_sq] at e
  linear_combination hc + e / 2

theorem minimizer_le (ha : D.Neutral A) (hs : S.Valid D.wt) (hk : D.ClipStable)
    (z : D.Refs S A) {s : ℝ} (hz : ∀ i, z i ≤ shift 0 s) :
    D.minimizer S z ≤ shift 0 (s * ∑ i, S.w i) := by
  let y := D.minimizer S z
  let t := s * ∑ i, S.w i
  let x := y ⊓ shift 0 t
  have hxy : x ≤ y := inf_le_left
  have hc := h.charge_diff hs hxy (w := fun _ => shift 0 s) hz
  rw [h.charge_scalar, h.charge_scalar] at hc
  have hd := BTMetric.dist_inf_right_le y (shift 0 t) (shift 0 t)
  rw [inf_idem] at hd
  rw [← h.unique ha hs z x (obj_le z x y t hc (hk.above ha y t) hd)]
  exact inf_le_right

theorem le_minimizer (ha : D.Neutral A) (hs : S.Valid D.wt) (hk : D.ClipStable)
    (z : D.Refs S A) {s : ℝ} (hz : ∀ i, shift 0 s ≤ z i) :
    shift 0 (s * ∑ i, S.w i) ≤ D.minimizer S z := by
  let y := D.minimizer S z
  let t := s * ∑ i, S.w i
  let x := y ⊔ shift 0 t
  have hyx : y ≤ x := le_sup_left
  have hc := h.charge_diff hs hyx (z := fun _ => shift 0 s) hz
  rw [h.charge_scalar, h.charge_scalar] at hc
  apply neg_le_neg at hc
  rw [neg_sub, neg_sub] at hc
  have hd := BTMetric.dist_sup_right_le y (shift 0 t) (shift 0 t)
  rw [sup_idem] at hd
  rw [← h.unique ha hs z x (obj_le z x y t hc (hk.below ha y t) hd)]
  exact le_sup_right

theorem theory (hk : D.ClipStable) (hp : D.Projects) : D.Theory where
  toGood := h.toGood
  rk_minimizer ha _ hs := h.rk_minimizer ha hs
  minimizer_act ha hb e _ hs := h.minimizer_act ha hb e hs
  minimizer_mul ha hb _ hs z w hz hw := h.minimizer_mul ha hb z w hz hw hp hs
  minimizer_tail {A} ha {S} hs z {s t} h0 ht := by
    let w : D.Refs S A := fun i => chop 0 (z i) s
    have hi := h.minimizer_le ha hs hk w (fun _ => chop_le _ _ h0)
    have lo := h.le_minimizer ha hs hk w (fun _ => le_chop ..)
    rw [neg_mul] at lo
    have e : chop 0 (D.minimizer S w) t = D.minimizer S w :=
      chop_eq_self ((shift_mono le_rfl (neg_le_neg ht)).trans lo) (hi.trans (shift_mono le_rfl ht))
    apply (dist_triangle _ (D.minimizer S w) _).trans
    have d := BTMetric.dist_chop_le 0 (D.minimizer S w) (D.minimizer S z) t
    rw [e, dist_comm _ (D.minimizer S z)] at d
    rw [two_mul]
    exact add_le_add (h.contraction ha hs z w) (d.trans (h.contraction ha hs z w))

end Optimizer
end OAI.NumberTheory.Langlands.LMS.ArithSetup
