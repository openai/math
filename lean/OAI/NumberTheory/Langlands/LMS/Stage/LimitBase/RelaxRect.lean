module

public import OAI.NumberTheory.Langlands.LMS.Stage.LimitBase.Relax
import OAI.NumberTheory.Langlands.LMS.Recovery
import OAI.NumberTheory.Langlands.BT.LimitComplete
import OAI.NumberTheory.Langlands.LMS.Basic

/-! # Recovery on lamps; passage of the rectangle inequality -/

public section

namespace OAI.NumberTheory.Langlands.LMS.Stage.LimitBase
open BTMetric Filter Topology

variable {ι : Type*} {U : Ultrafilter ι}
  {C : ι → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac} [Tensor D] [Rows D] {V : Type*} {n : V → ℝ}
  {R : Row.Limit U C D} {S : ∀ i, Stage (C i) n} (P : LimitBase R S)
  {A B : Row D} {a : ∀ i, Row (C i)}
  [(UFrame.mk U).CI]

private lemma slab (ha : R.Rep a A) {X : P.G A} (lamp : IsLamp X) :
    ∃ x, (P.gen.row ha).Strong x X ∧ Read U (fun i => (S i).ht.d (x i)) (P.val X) ∧
      ∀ i, x i ∈ Set.Icc 0 (shift 0 1) := by
  obtain ⟨y, hy, lim⟩ := P.attain ha X
  let x i := y i ⊓ shift 0 1 ⊔ 0
  have hx : (P.gen.row ha).Strong x X := by
    have hz := BT.Limit.Strong.zero (P.gen.row ha)
    simpa only [inf_of_le_left lamp.le_one, sup_of_le_left lamp.nonneg]
      using (hy.inf (hz.shift 1)).sup hz
  have le (i) : (S i).ht.d (y i) ≤ (S i).ht.d (x i) := by
    simpa [x] using (S i).d_clamp (y i) 0 1
  obtain ⟨d, ub, read⟩ := P.upper hx.rep
  have eq := ub.antisymm (le_of_tendsto_of_tendsto' lim read.lim le)
  exact ⟨x, hx, eq ▸ read, fun _ =>
    ⟨le_sup_right, sup_le inf_le_right (le_shift 0 zero_le_one)⟩⟩

variable [P.G.Cone]
  (pair : ∀ i {A} (x : (S i).G A), Supermodular (pairing x))
include pair

lemma realize_lamp (ha : R.Rep a A) {X : P.G A} (lamp : IsLamp X) (hb : ⊥ < P.val X) :
    ∃ y, (P.gen.row ha).Strong y X ∧ Read U (fun i => (S i).ht.d (y i)) (P.val X) ∧
      ∀ᶠ i in U, IsLamp (y i) := by
  obtain ⟨x, hx, dx, box⟩ := P.slab ha lamp
  let defect i := rk (x i) - dist (x i) 0 ^ 2
  have hdef : Tendsto defect U (𝓝 0) := by
    simpa [lamp_norm_sq lamp] using ((P.gen.row ha).tendsto_rk hx.rep).sub
      ((hx.rep.strong_iff.mp hx).pow 2)
  refine (P.attain_approx hx (fun _ => IsLamp) hb ?_).2.imp
    fun y ⟨hy, lampy, lim⟩ => ⟨hy, ⟨lim rfl, P.val_finite X⟩, lampy⟩
  intro d hd ε he
  obtain ⟨c, dc, hc⟩ := EReal.exists_between_coe_real hd
  obtain ⟨K, Klarge⟩ := exists_gt (max 0 (-c / ε^2))
  have Kpos := (max_lt_iff.mp Klarge).1.le
  have big := (div_lt_iff₀ (sq_pos_of_pos he)).mp (max_lt_iff.mp Klarge).2
  have tilt := (dx.add (read_coe (hdef.const_mul (-K)))).lim
  rw [mul_zero, EReal.coe_zero, add_zero] at tilt
  filter_upwards [tilt.eventually_const_le hc] with i hi
  obtain ⟨z, hz, bd⟩ := (S i).recover_lamp (box i) (pair i _) Kpos
  have bound : ↑(c + K * dist (x i) z ^ 2) ≤ (S i).ht.d z := by
    refine le_trans ?_ bd
    rw [EReal.coe_add]
    refine (add_le_add hi le_rfl).trans_eq ?_
    rw [add_assoc, ← EReal.coe_add]
    congr 2
    unfold defect
    ring
  refine ⟨z, ?_, dc.le.trans ((EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right
    (mul_nonneg Kpos (sq_nonneg _)))).trans bound), hz⟩
  by_contra! fail
  have high := big.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le fail 2) Kpos)
  exact (EReal.coe_pos.mpr (neg_lt_iff_pos_add'.mp high)).not_ge
    (bound.trans ((S i).neutral.nonpos _))

lemma val_rect (rect : ∀ᶠ i in U, (S i).ht.Rect)
    {X : P.G A} {Y : P.G B} (lampX : IsLamp X) (lampY : IsLamp Y) :
    ↑(rk Y) * P.val X + ↑(rk X) * P.val Y ≤
      P.val (P.G.mul X 0 ⊓ P.G.mul 0 Y) := by
  by_cases xz : X = 0
  · subst X
    rw [inf_of_le_left (P.G.mul_mono le_rfl lampY.nonneg)]
    simp [P.val_zero]
  by_cases yz : Y = 0
  · subst Y
    rw [inf_of_le_right (P.G.mul_mono lampX.nonneg le_rfl)]
    simp [P.val_zero]
  have px := (sq_pos_of_pos (dist_pos.mpr xz)).trans_eq (lamp_norm_sq lampX)
  have py := (sq_pos_of_pos (dist_pos.mpr yz)).trans_eq (lamp_norm_sq lampY)
  rcases (bot_le (a := P.val X)).eq_or_lt with h|h
  · rw [← h, EReal.mul_bot_of_pos (EReal.coe_pos.mpr py), EReal.bot_add]
    exact bot_le
  rcases (bot_le (a := P.val Y)).eq_or_lt with k|k
  · rw [← k, EReal.mul_bot_of_pos (EReal.coe_pos.mpr px), EReal.add_bot]
    exact bot_le
  obtain ⟨a, ha⟩ := R.surj A
  obtain ⟨b, hb⟩ := R.surj B
  obtain ⟨x, hx, dx, lx⟩ := P.realize_lamp pair ha lampX h
  obtain ⟨y, hy, dy, ly⟩ := P.realize_lamp pair hb lampY k
  have lhs := ((dx.scale ((P.gen.row hb).tendsto_rk hy.rep) py).add
    (dy.scale ((P.gen.row ha).tendsto_rk hx.rep) px)).lim
  obtain ⟨d, le, lim⟩ := P.get_limit ((P.gen.row (R.rep_mul ha hb)).rep_inf
    (P.gen.rep_mul hx.rep (P.gen.row hb).rep_zero)
    (P.gen.rep_mul (P.gen.row ha).rep_zero hy.rep))
  refine le_trans (le_of_tendsto_of_tendsto lhs lim ?_) le
  filter_upwards [rect, lx, ly] with i ri xi yi using ri xi yi

end OAI.NumberTheory.Langlands.LMS.Stage.LimitBase
