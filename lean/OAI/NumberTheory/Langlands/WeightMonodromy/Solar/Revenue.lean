module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.ThreadConnect
public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Tensor.BasicOps

/-!
# Detector revenue and thermal switch API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Bose Tensor Thread

/-!
## Revenue

Absolute-position terminal sheets include a negative rent (wire width).
`rev` re-evaluates the revenue moving the terminal left and crediting
rent savings accordingly.
-/

section

variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
  {p : Price Space K} {τ}

def rev (p : Price Space K) (d : ℝ) (x y : Sheet Space (I → K)) : EReal :=
  p.cost (connect (-d) x y) + ↑(d * logCard I)

namespace Rev

lemma connect_zero (x y : Sheet Space (I → K)) :
    connect 0 x y = x.zipWith y dotProduct := by
  have e : (pt 0 0 + ·) = id := funext fun _ => zero_add _
  rw [connect, e, Sheet.place_id]

lemma zero (p : Price Space K) (x y : Sheet Space (I → K)) :
    rev p 0 x y = p.cost (x.zipWith y dotProduct) := by
  rw [rev, neg_zero, connect_zero, zero_mul, EReal.coe_zero, add_zero]

lemma move (hp : ConnectLaw p) (x y : Sheet Space (I → K))
    {a d : ℝ} (had : a ≤ d) :
    rev p a x y ≤ rev p d x y := by
  unfold rev
  apply (add_le_add_left (hp.move (-d) (-a) x y) _).trans
  rw [add_assoc, ← EReal.coe_add, abs_of_nonneg (by linarith),
    ← add_mul, show -a - -d + a = d by ring]

lemma sew (hp : ConnectLaw p) (a d : ℝ) (x y : Sheet Space (I → K)) :
    rev p d x y ≤ rev p (-a) x (label 0 id) + rev p (d+a) (label 0 id) y := by
  unfold rev
  rw [add_add_add_comm _ (↑(-a * logCard I) : EReal), ← EReal.coe_add, ← add_mul,
    show -a + (d+a) = d by ring, neg_neg]
  apply add_le_add_left
  simpa only [show a + -(d+a) = -d by ring] using hp.sew a (-(d+a)) x y

variable [SheetAPI] (hp : p.Law τ)
include hp

lemma shift_left (d : ℝ) (x y : Sheet Space (I → K)) (c : ℝ) :
    rev p d (x.shift c) y = rev p d x y + ↑c := by
  unfold rev connect
  rw [Sheet.zipWith_shift_left, hp.sheet.shift, add_right_comm]

lemma shift_right (d : ℝ) (x y : Sheet Space (I → K)) (c : ℝ) :
    rev p d x (y.shift c) = rev p d x y + ↑c := by
  unfold rev connect
  rw [Sheet.place_shift, Sheet.zipWith_shift_right, hp.sheet.shift, add_right_comm]

lemma prod [Nonempty I] [Nonempty J] (d : ℝ)
    (x y : Sheet Space (I → K)) (x' y' : Sheet Space (J → K)) :
    rev p d (outer x x') (outer y y') = rev p d x y + rev p d x' y' := by
  unfold rev
  rw [connect_outer, hp.sheet.mul, logCard_prod, mul_add, EReal.coe_add, add_add_add_comm]

end Rev

def last {R : Type} (L : ℝ) (y : Sheet Space (I → R)) : Sheet Space (I → R) :=
  (y.place (pt L 0 + ·)).shift (-(L * logCard I))

lemma Rev.last_eq [SheetAPI] (hp : p.Law τ) (L d : ℝ) (x y : Sheet Space (I → K)) :
    rev p d x (last L y) = rev p (d-L) x y := by
  rw [last, Rev.shift_right hp, rev, rev]
  have e : pt (-d) 0 + pt L 0 = pt (-(d-L)) 0 := by
    change pt (-d + L) (0+0) = _
    rw [zero_add, neg_sub, add_comm, sub_eq_add_neg]
  unfold connect
  rw [Sheet.place_place]
  simp only [← add_assoc, e]
  rw [add_assoc, ← EReal.coe_add, sub_mul, ← sub_eq_add_neg]

end


/-! ## Thermal seam notation

`t` is large; the natural unit of length is `i.s * t`. Revenue at near jump `u`
is converted to the energy scale multiplying by `t / i.s`.
-/

variable {K : Type} [Field K]

def earn {I : Type} [Fintype I] (i : Index) (p : Price Space K) (t u : ℝ)
    (l r : Sheet Space (I → K)) : EReal :=
  ↑(t/i.s) * rev p (i.s * (u*t)) l r

variable {T : Thermal K} {A : Row Wires}

def income (t u : ℝ) (x : T.Raw A) (i : Index) (w : T.Sample i) :
    Sheet Space (A.Raw i.n → K) → EReal :=
  earn i (T.p i w) t u (x.dn i (T.tag i w))

lemma rev_price (t J : ℝ) (x y : T.Raw A) (i : Index) (w : T.Sample i) :
    ↑(t/i.s) * rev (T.p i w) (-(i.s * J)) (x.dn i (T.tag i w)) (y.up i (T.tag i w)) =
    (t:EReal) * T.price x y J i w := by
  have k := i.s_pos
  rw [rev, Thermal.price, neg_neg]
  generalize (T.p i w).cost _ = c
  let d := -(i.s * J) * logCard (A.Raw i.n)
  rw [EReal.coe_div, div_eq_mul_inv, mul_assoc, mul_comm (i.s : EReal)⁻¹,
    ← div_eq_mul_inv, EReal.add_div_of_nonneg_right (by positivity), ← EReal.coe_div,
    show d/i.s = -(J * logCard (A.Raw i.n)) by unfold d; field_simp,
    EReal.coe_neg]
  rfl

lemma income_last [SheetAPI] (t u D : ℝ) (x y : T.Raw A) (i : Index) (w : T.Sample i) :
    income t u x i w (last (i.s * (D*t)) (y.up i (T.tag i w))) =
      (t:EReal) * T.price x y ((D-u)*t) i w := by
  rw [income, earn, Rev.last_eq (T.law i w).toLaw, ← rev_price,
    show i.s * (u*t) - i.s * (D*t) = -(i.s * ((D-u)*t)) by ring]

lemma income_sew [ConnectAPI] {t : ℝ} (ht : 0 ≤ t) (u : ℝ)
    (x : T.Raw A) (i : Index) (w : T.Sample i) (r : Sheet Space (A.Raw i.n → K)) :
    income t u x i w r ≤ (t:EReal) * T.price x 0 t i w + income t (u+1) (0 : T.Raw A) i w r := by
  have h : 0 ≤ (↑(t/i.s):EReal) := EReal.coe_nonneg.mpr (div_nonneg ht i.s_pos.le)
  rw [income, earn, ← rev_price, income, earn, Thermal.Raw.up_zero, Thermal.Raw.dn_zero,
    ← EReal.left_distrib_of_nonneg_of_ne_top h (by simp),
    show i.s * ((u+1)*t) = i.s * (u*t) + i.s*t by ring]
  exact mul_le_mul_of_nonneg_left (Rev.sew (T.connectLaw i w) ..) h

/-- Site within square-root distance of the axis in a given range. -/
def Rail (i : Index) (a b : ℝ) (z : Space) : Prop :=
  ∃ x ∈ Set.Icc a b, ‖z - pt (i.s * x) 0‖ ≤ Real.sqrt i.s

def Outpost (i : Index) (U S t : ℝ) {R : Type} (r : Sheet Space R) : Prop :=
  ∀ z ∈ r.support, Rail i (U*t) (S*t) z

open Filter

/-- Asymptotic calibration switch. All bounds use energy units `t / i.s`.
The inactive right option is implicit: partner y at gap (U+l)t. Among the
hypotheses, b bounds its shifted price against x. y against the same option
is asymptotically nil at both gaps by the partnership law. -/
class KickAPI : Prop where
  kick {K : Type} [Field K] {T : Thermal K} {A : Row Wires} {x y : T.Raw A}
    (hx : x.Good) (hy : y.Good) {l U S t a c top ε : ℝ} (hl : 0 < l) (hU : 0 < U)
    (hS : U + l < S) (ht : 0 < t) (hac : a ≤ c) (htop : 0 ≤ top) (hε : 0 < ε)
    (lo : ℝ) :
    ∀ᶠ i in omega.f, ∀ (w : T.Sample i) (r : Sheet Space (A.Raw i.n → K)),
      Outpost i U S t r →
      ∀ (b : ℝ), lo ≤ b → b ≤ top →
      (t:EReal) * T.price x y (l*t) i w ≤ b →
      income t 0 y i w r ≤ a →
      income t U y i w r ≤ c →
      income t U x i w r ≤ c →
      income t 0 x i w r ≤ ↑(a + b + l/U * (c-a+(top-b)) + ε)

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
