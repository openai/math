module

public import OAI.Yamabe.Surgery.Drilling.CapChart
import OAI.Yamabe.Manifolds.Differentiate.Rules
import OAI.Yamabe.Manifolds.TorusDifferential
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The fibers of the angle-doubling map are the orbits of the deck involution.
This gives an embedded chart for the cap and explicit differential formulas.
-/

namespace OAI

noncomputable section

namespace Yamabe.Surgery.Drilling

open Manifolds

/-! ## Double angle -/

private def halfTurn : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)

private theorem halfTurn_add : halfTurn + halfTurn = 0 := by
  rw [halfTurn, ← AddCircle.coe_add, add_halves]
  simp

private theorem exp_halfTurn : (AddCircle.toCircle halfTurn : ℂ) = -1 := by
  rw [halfTurn, AddCircle.toCircle_apply_mk,
    show 2 * Real.pi / 1 * (1 / 2) = Real.pi by ring]
  simp [Circle.coe_exp]

private theorem eq_or_halfTurn {a b : UnitAddCircle}
    (h : (2 : ℕ) • a = (2 : ℕ) • b) : a = b ∨ a = b + halfTurn := by
  have hs : (AddCircle.toCircle a : ℂ) ^ 2 = (AddCircle.toCircle b : ℂ) ^ 2 := by
    rw [← Circle.coe_pow, ← Circle.coe_pow, ← AddCircle.toCircle_nsmul,
      ← AddCircle.toCircle_nsmul, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · exact .inl (AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective he))
  right
  apply AddCircle.injective_toCircle one_ne_zero
  apply Circle.coe_injective
  rw [AddCircle.toCircle_add, Circle.coe_mul, exp_halfTurn, mul_neg_one, he]

/-- The deck swap in adapted cover coordinates. -/
private def swap (w : AmbientCapPoint) : AmbientCapPoint := (w.1, w.2.1 + halfTurn, w.2.2)

private theorem doubleAngle_swap (w : AmbientCapPoint) : doubleAngle (swap w) = doubleAngle w := by
  simp only [swap, doubleAngle, smul_add]
  rw [show (2 : ℕ) • halfTurn = 0 by rw [two_smul, halfTurn_add], add_zero]

private theorem doubleAngle_fiber {v w : AmbientCapPoint} (h : doubleAngle v = doubleAngle w) :
    v = w ∨ v = swap w := by
  have hz := congrArg Prod.fst h
  have hb := congrArg (fun p => p.2.2) h
  rcases eq_or_halfTurn (a := v.2.1) (b := w.2.1) (congrArg (fun p => p.2.1) h) with ha | ha
  · exact .inl (Prod.ext hz (Prod.ext ha hb))
  exact .inr (Prod.ext hz (Prod.ext ha hb))

private def halve (w : AmbientCapPoint) : AmbientCapPoint :=
  (w.1, ((circleLog w.2.1 / 2 : ℝ) : UnitAddCircle), w.2.2)

private theorem doubleAngle_halve (w : AmbientCapPoint) : doubleAngle (halve w) = w := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  simp [doubleAngle, halve, two_smul, ← AddCircle.coe_add]

public theorem surjective_doubleAngle :
    Function.Surjective doubleAngle :=
  fun w => ⟨halve w, doubleAngle_halve w⟩

private theorem halfBack_swap (k : ℝ) (w : AmbientCapPoint) :
    halfBack k (swap w) = deck (halfBack k w) := by
  have h8 : (8 : ℕ) • halfTurn = 0 := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, mul_smul, two_smul, halfTurn_add, smul_zero]
  have h3 : (3 : ℕ) • halfTurn = -halfTurn := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, add_smul, one_smul, two_smul, halfTurn_add, zero_add]
    exact eq_neg_of_add_eq_zero_left halfTurn_add
  simp only [halfBack, swap, deck, AddCircle.toCircle_add, Circle.coe_mul, exp_halfTurn,
    smul_add, h8, h3]
  rw [← halfTurn]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp; ring
  · dsimp; abel
  · dsimp; abel

public theorem norm_halfBack (k : ℝ) (w : AmbientCapPoint) :
    ‖(halfBack k w).1‖ = |k| * ‖w.1‖ := by
  simp [halfBack]

/-- Explicit inverse: undo the unimodular angular map first,
then use α to undo the rotation of the disk. -/
private def halfFwd (k : ℝ) (w : AmbientCapPoint) : AmbientCapPoint :=
  let a := (8 : ℕ) • w.2.1 + (21 : ℕ) • w.2.2
  ((k : ℂ)⁻¹ * (AddCircle.toCircle (-a) : ℂ) * w.1,
    a, (3 : ℕ) • w.2.1 + (8 : ℕ) • w.2.2)

private theorem halfFwd_back {k : ℝ} (hk : 0 < k) (w : AmbientCapPoint) :
    halfFwd k (halfBack k w) = w := by
  have ha : (8 : ℕ) • ((8 : ℕ) • w.2.1 - (21 : ℕ) • w.2.2) +
      (21 : ℕ) • (-((3 : ℕ) • w.2.1) + (8 : ℕ) • w.2.2) = w.2.1 := by abel
  have he : (AddCircle.toCircle w.2.1 : ℂ) ≠ 0 := by simp
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [halfFwd, halfBack, ha, AddCircle.toCircle_neg, Circle.coe_inv]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · dsimp
    field_simp
  · dsimp; abel

private theorem halfBack_fwd {k : ℝ} (hk : 0 < k) (w : AmbientCapPoint) :
    halfBack k (halfFwd k w) = w := by
  have he : (AddCircle.toCircle ((8 : ℕ) • w.2.1 + (21 : ℕ) • w.2.2) : ℂ) ≠ 0 := by simp
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [halfBack, halfFwd, AddCircle.toCircle_neg, Circle.coe_inv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp
    field_simp
  · dsimp; abel
  · dsimp; abel

public theorem bijective_halfBack {k : ℝ} (hk : 0 < k) :
    Function.Bijective (halfBack k) :=
  ⟨Function.LeftInverse.injective (halfFwd_back hk),
   Function.RightInverse.surjective (halfBack_fwd hk)⟩

variable {X : Type} [TopologicalSpace X] [Space X] {raw : AmbientCapPoint → X} {δ : ℝ}

public theorem DoubleCornerChart.capped_doubleAngle
    (ht : DoubleCornerChart δ raw) (k : ℝ) (w : AmbientCapPoint)
    (hw : ‖(halfBack k w).1‖ < δ) :
    capped k raw (doubleAngle w) = raw (halfBack k w) := by
  let v := halve (doubleAngle w)
  have hv : ‖(halfBack k v).1‖ < δ := by
    rw [norm_halfBack] at *
    exact hw
  change raw (halfBack k v) = _
  apply (ht.fiber _ _ hv hw).mpr
  rcases doubleAngle_fiber (v := v) (w := w) (doubleAngle_halve _) with h | h
  · rw [h]
    exact .inl rfl
  · rw [h, halfBack_swap]
    exact .inr rfl

private theorem halfBack_small {r k : ℝ} (hk : 0 < k) (hs : k * r ≤ δ)
    (w : AmbientCapPoint) (hw : ‖w.1‖ < r) : ‖(halfBack k w).1‖ < δ := by
  rw [norm_halfBack, abs_of_pos hk]
  exact (mul_lt_mul_of_pos_left hw hk).trans_le hs

private theorem capped_injective {r k : ℝ} (ht : DoubleCornerChart δ raw)
    (hk : 0 < k) (hs : k * r ≤ δ)
    {v w : AmbientCapPoint} (hv : ‖v.1‖ < r) (hw : ‖w.1‖ < r)
    (eq : capped k raw v = capped k raw w) : v = w := by
  obtain ⟨v, rfl⟩ := surjective_doubleAngle v
  obtain ⟨w, rfl⟩ := surjective_doubleAngle w
  have hv' := halfBack_small hk hs v hv
  have hw' := halfBack_small hk hs w hw
  rw [DoubleCornerChart.capped_doubleAngle ht _ _ hv', DoubleCornerChart.capped_doubleAngle ht _ _ hw'] at eq
  rcases (ht.fiber _ _ hv' hw').mp eq with h | h
  · rw [(bijective_halfBack hk).injective h]
  rw [← halfBack_swap] at h
  rw [(bijective_halfBack hk).injective h, doubleAngle_swap]

public theorem DoubleCornerChart.mono
    (ht : DoubleCornerChart δ raw) {r : ℝ} (hr : 0 < r) (h : r ≤ δ) :
    DoubleCornerChart r raw :=
  ⟨hr, fun v w hv hw => ht.fiber v w (hv.trans_le h) (hw.trans_le h),
    fun w hw => ht.la w (hw.trans_le h)⟩

public theorem CornerChart.mono {c : AmbientCapPoint → X}
    (ht : CornerChart δ c) {r : ℝ} (hr : 0 < r) (h : r ≤ δ) :
    CornerChart r c :=
  ⟨hr, fun hv hw => ht.inj (hv.trans_le h) (hw.trans_le h),
    fun w hw => ht.la w (hw.trans_le h)⟩

/-! ## Local diffeomorphisms -/

private theorem localDiffeomorphismAt_double_angle (a : UnitAddCircle) :
    LocalDiffeomorphismAt ⊤ (fun x : UnitAddCircle => (2 : ℕ) • x) a := by
  have hr (t : ℝ) : LocalDiffeomorphismAt ⊤ (fun x : ℝ => x + x) t :=
    ⟨fun x => x * (1 / 2), smoothAt_id.add smoothAt_id, smoothAt_id.mul smoothAt_const,
     .of_forall (fun _ => by ring), .of_forall (fun _ => by ring)⟩
  rw [← coe_circleLog a]
  apply (localDiffeomorphismAt_coe_circle _).comp_right_iff.mp
  have e : (fun x : UnitAddCircle => (2 : ℕ) • x) ∘ (fun t : ℝ => (t : UnitAddCircle)) =
      (fun t : ℝ => (t : UnitAddCircle)) ∘ (fun t => t + t) := by
    funext; simp [two_smul]
  rw [e]
  exact (localDiffeomorphismAt_coe_circle _).comp (hr _)

public theorem localDiffeomorphismAt_doubleAngle
    (w : AmbientCapPoint) : LocalDiffeomorphismAt ⊤ doubleAngle w :=
  LocalDiffeomorphismAt.id.prodMap ((localDiffeomorphismAt_double_angle w.2.1).prodMap LocalDiffeomorphismAt.id)

public theorem localDiffeomorphismAt_halfBack {k : ℝ}
    (hk : 0 < k) (w : AmbientCapPoint) :
    LocalDiffeomorphismAt ⊤ (halfBack k) w := by
  refine ⟨halfFwd k, ?_, ?_, .of_forall (halfFwd_back hk), .of_forall (halfBack_fwd hk)⟩
  · unfold halfBack
    simp only [← natCast_zsmul]
    jet
  · unfold halfFwd
    simp only [← natCast_zsmul]
    jet

public theorem DoubleCornerChart.capped {r k : ℝ}
    (ht : DoubleCornerChart δ raw)
    (hk : 0 < k) (hr : 0 < r) (hs : k * r ≤ δ) :
    CornerChart r (capped k raw) where
  pos := hr
  inj hv hw := capped_injective ht hk hs hv hw
  la w hw := by
    obtain ⟨w, rfl⟩ := surjective_doubleAngle w
    change ‖w.1‖ < r at hw
    apply (localDiffeomorphismAt_doubleAngle w).comp_right_iff.mp
    apply ((ht.la _ (halfBack_small hk hs w hw)).comp (localDiffeomorphismAt_halfBack hk w)).congr
    filter_upwards [continuousAt_fst.norm.eventually (gt_mem_nhds hw)] with v hv
    exact DoubleCornerChart.capped_doubleAngle ht k v (halfBack_small hk hs v hv)

/-! ## Differentials in the double chart -/

public theorem diff_doubleAngle (w : AmbientCapPoint)
    (v : ℂ × ℝ × ℝ) :
    diff doubleAngle w v = (v.1, 2 * v.2.1, v.2.2) := by
  unfold doubleAngle
  simp only [← natCast_zsmul]
  dy
  simp

public theorem diff_halfBack (k : ℝ) (w : AmbientCapPoint)
    (v : ℂ × ℝ × ℝ) :
    diff (halfBack k) w v =
      ((k : ℂ) * (AddCircle.toCircle w.2.1 : ℂ) *
          (v.1 + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * w.1 * (v.2.1 : ℂ)),
       8 * v.2.1 - 21 * v.2.2, -(3 * v.2.1) + 8 * v.2.2) := by
  unfold halfBack
  simp only [← natCast_zsmul]
  dy
  simp
  ring

end Yamabe.Surgery.Drilling

end

end OAI
