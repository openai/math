module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Rates

/-!
# From layer tails to clipped slot tolls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

variable {M : Ac.{0}} [Abel M]
variable {H S v : ℝ}

lemma TailBound.scale {Y : M} {w d : M → ℝ} (h : TailBound w d H S v Y)
    {c : ℝ} (hc : 0 < c) :
    TailBound w (fun e => d e / c) (H/c) (S/c) (v/c^2) Y where
  upper U := by simpa only [mul_div_right_comm] using div_le_div_of_nonneg_right (h.upper U) hc.le
  lower U := by
    simpa only [mul_div_right_comm,neg_div] using div_le_div_of_nonneg_right (h.lower U) hc.le
  tail U := by
    have e : v / c^2 / (S/c) = v / S / c := by
      simp only [div_eq_mul_inv, mul_inv, inv_inv]; field_simp
    rw [e]
    simpa only [sub_div,mul_div_right_comm,neg_div] using
      div_le_div_of_nonneg_right (h.tail U) hc.le

/-- Clipped degree inequalities (with parameters after scaling). -/
structure Clip {L : Type*} [CompleteLattice L] [Ranked L]
    (d : L → ℝ) (H S v : ℝ) : Prop where
  upper x : d x ≤ H * rk x
  lower x : d x ≤ d ⊤ + S * (rk (⊤ : L) - rk x)
  tail x : d x ≤ d ⊤ + H * (rk (⊤ : L) - rk x) + v / S * rk (⊤ : L)


private lemma pay_dist {L : Type*} [CompleteLattice L] [Ranked L]
    {H R : ℝ} (hH : 0 ≤ H) (le : H ≤ R) (x y : L) :
    H * (rk x - rk y) ≤ R * rdist x y :=
  (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_rk_sub_le_rdist ..)) hH).trans
    (mul_le_mul_of_nonneg_right le (rdist_nonneg ..))

namespace Stage

variable {C D : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Measured D]
    {W : Backstage C M} {f : TFun C D}
variable {X : Stage f} {A : W.Lift X.raw} {d : M → ℝ} {R : ℝ}

lemma Paid.clip [LengthComplete D] (h : X.Paid A d R) (hH : 0 ≤ H) (le : H ≤ S) (hR : S ≤ R)
    (t : TailBound (activeWt f W) d H S v A.obj) :
    Clip (X.rent A d R) H S v := by
  have mass (U) := X.rk_project A h.toStudio U
  have diff (U : Sb A.obj) := h.charge.add U.short
  constructor
  · intro x
    apply ciSup_le
    intro U; unfold offer
    have p := pay_dist hH (le.trans hR) (X.project A U) x
    rw [rdist_comm, mass] at p
    linarith only [p,t.upper U]
  · intro x
    rw [h.top]
    apply ciSup_le
    intro U; unfold offer
    have l := t.lower U
    rw [← X.rk_quot A h.toStudio] at l
    linarith only [l,diff U,pay_dist (hH.trans le) hR x (X.project A U)]

  · intro x
    rw [h.top]
    apply ciSup_le
    intro U; unfold offer
    have l := t.tail U
    rw [X.activeWt_eq A, ← Sb.rk_top, ← X.rk_quot A h.toStudio] at l
    linarith only [l,diff U,pay_dist hH (le.trans hR) x (X.project A U)]

variable {J L : Type} [Fintype J]

structure Lamp (X : Stage f) (A : W.Lift X.raw)
    (B : Book M J L) (q : Params) (v : ℝ) : Prop extends Regime W f B q where
  light : B.Light W (wt f) q.H q.S v A.obj
  cost : 0 ≤ v

namespace Lamp

variable {B : Book M J L} {q : Params}
variable (h : X.Lamp A B q v) (s : Dial L) {x : J → ℝ}
include h

lemma tail (hx : InCube x) (Z : C) :
    TailBound (activeWt f W) (B.rate q s x)
      (q.H/q.c) (q.S/q.c) (v/q.c^2) (W.act Z A.obj) :=
  (h.light s.addr _ (s.inCube hx) Z).scale h.valid.c_pos

lemma S_le : q.S / q.c ≤ q.R :=
  (div_le_self (h.valid.H_pos.le.trans h.valid.hS) h.valid.c_one).trans h.valid.s_le

lemma H_le : q.H/q.c ≤ q.S/q.c :=
  div_le_div_of_nonneg_right h.valid.hS h.valid.c_pos.le

lemma paid (hx : InCube x) : X.Paid A (B.rate q s x) q.R where
  toPermit := h.rate s x
  bounds Z := {
    upper := fun U => ((h.tail s hx Z).upper U).trans
      (mul_le_mul_of_nonneg_right (h.H_le.trans h.S_le) (activeWt_nonneg ..))
    lower := fun U => (neg_le_neg
      (mul_le_mul_of_nonneg_right h.S_le (activeWt_nonneg ..))).trans
      ((h.tail s hx Z).lower U)
  }


lemma clip [LengthComplete D] (hx : InCube x) (Z : Stage f) :
    Clip ((Z.tensor X).rent (A.pad Z.raw) (B.rate q s x) q.R)
      (q.H/q.c) (q.S/q.c) (v/q.c^2) :=
  ((h.paid s hx).pad Z).clip (div_nonneg h.valid.H_pos.le h.valid.c_pos.le)
    h.H_le h.S_le (h.tail s hx Z.raw)

end Lamp

end Stage

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
