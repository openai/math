module

public import OAI.NumberTheory.Langlands.Win.WinRoom
public import OAI.NumberTheory.Langlands.BTWin.Window
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Window formulas in a room
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win.Room

variable {C : Ac.{0}} [Abel C] [Measured C] {X : Win C} {c : Clock X} {r : ℝ}
  (Q : Room c r) {a b d e : ℝ}

theorem lift_mono : Monotone (Q.lift (a := a) (b := b)) :=
  fun _ _ => Q.lift_le.mpr

theorem lift_inj : Function.Injective (Q.lift (a := a) (b := b)) :=
  Function.LeftInverse.injective Q.cut_lift

theorem cut_mono (a b : ℝ) : Monotone (Q.cut a b) := by
  intro x y h
  rw [← Q.lift_le, Q.lift_cut, Q.lift_cut]
  exact sup_le_sup (inf_le_inf h le_rfl) le_rfl

theorem shift_le_lift (U : Sb (X a b)) : BT.shift 0 a ≤ Q.lift U := by
  rw [← Q.cut_lift U, Q.lift_cut]
  exact le_sup_right

theorem lift_le_shift (h : a ≤ b) (U : Sb (X a b)) : Q.lift U ≤ BT.shift 0 b := by
  rw [← Q.cut_lift U, Q.lift_cut]
  exact sup_le inf_le_right (shift_mono le_rfl h)

theorem lift_of_ge (h : b ≤ a) (U : Sb (X a b)) : Q.lift U = BT.shift 0 a := by
  rw [← Q.cut_lift U, Q.lift_cut]
  exact sup_eq_right.mpr (inf_le_right.trans (shift_mono le_rfl h))

theorem isScalarBound_lift (U : Sb (X a b)) : IsScalarBound 0 (Q.lift U) := by
  rcases le_total a b with h | h
  · exact .of_le (Q.shift_le_lift U) (Q.lift_le_shift h U)
  · rw [Q.lift_of_ge h]
    exact .of_le le_rfl le_rfl

theorem lift_cut_of_mem {x : Q} (hl : BT.shift 0 a ≤ x) (hu : x ≤ BT.shift 0 b) :
    Q.lift (Q.cut a b x) = x := by
  rw [Q.lift_cut, inf_eq_left.mpr hu, sup_eq_left.mpr hl]

@[simp]
theorem lift_bot (a b : ℝ) : Q.lift (⊥ : Sb (X a b)) = BT.shift 0 a := by
  refine le_antisymm ?_ (Q.shift_le_lift _)
  refine (Q.lift_mono (bot_le (a := Q.cut a b (BT.shift 0 a)))).trans ?_
  rw [Q.lift_cut]
  exact sup_le inf_le_left le_rfl

theorem lift_top (h : a ≤ b) : Q.lift (⊤ : Sb (X a b)) = BT.shift 0 b :=
  le_antisymm (Q.lift_le_shift h _) <|
    (Q.lift_cut_of_mem (shift_mono le_rfl h) le_rfl).ge.trans (Q.lift_mono le_top)

@[simp]
theorem lift_inf (U V : Sb (X a b)) : Q.lift (U ⊓ V) = Q.lift U ⊓ Q.lift V := by
  rcases le_total b a with h | h
  · simp [Q.lift_of_ge h]
  apply le_antisymm (le_inf (Q.lift_mono inf_le_left) (Q.lift_mono inf_le_right))
  have he := Q.lift_cut_of_mem (le_inf (Q.shift_le_lift U) (Q.shift_le_lift V))
    (inf_le_left.trans (Q.lift_le_shift h U))
  exact he.ge.trans (Q.lift_mono (le_inf (Q.lift_le.mp (he.le.trans inf_le_left))
    (Q.lift_le.mp (he.le.trans inf_le_right))))

@[simp]
theorem lift_sup (U V : Sb (X a b)) : Q.lift (U ⊔ V) = Q.lift U ⊔ Q.lift V := by
  rcases le_total b a with h | h
  · simp [Q.lift_of_ge h]
  apply le_antisymm _ (sup_le (Q.lift_mono le_sup_left) (Q.lift_mono le_sup_right))
  have he := Q.lift_cut_of_mem ((Q.shift_le_lift U).trans le_sup_left)
    (sup_le (Q.lift_le_shift h U) (Q.lift_le_shift h V))
  exact (Q.lift_mono (sup_le (Q.lift_le.mp (le_sup_left.trans he.ge))
    (Q.lift_le.mp (le_sup_right.trans he.ge)))).trans he.le

@[simp]
theorem gap_lift (U V : Sb (X a b)) : gap (Q.lift U) (Q.lift V) = gap U V := by
  rw [gap, ← Q.lift_inf, Q.rk_lift, Q.rk_lift, add_sub_add_left_eq_sub, gap]

theorem move_cut (s a b : ℝ) (x : Q) :
    c.move s (Q.cut a b x) = Q.cut (a+s) (b+s) (BT.shift x s) := by
  apply Q.lift_inj
  rw [Q.lift_move, Q.lift_cut, Q.lift_cut, shift_sup, shift_inf, shift_shift, shift_shift]

theorem cut_lift_of_le (had : a ≤ d) (hde : d ≤ e) (heb : e ≤ b) (U : Sb (X a b)) :
    Q.cut d e (Q.lift U) = (X.ch a e d e).push ((X.ch a e a b).pull U) := by
  apply Q.lift_inj
  rw [Q.lift_cut, Q.lift_push had le_rfl, Q.lift_pull le_rfl heb (had.trans hde)]

theorem cut_lift_strict (had : a ≤ d) (hde : d ≤ e) (heb : e ≤ b)
    {U : ∀ a b, Sb (X a b)} {s} (h : Strict X U s) :
    Q.cut d e (Q.lift (U a b)) = U d e := by
  rw [Q.cut_lift_of_le had hde heb, h.pull (had.trans hde) heb, h.push had hde]

/-- Identification of normalized windows with window subobjects. -/
def win (w : PosReal) : Sb (X 0 w) ≃o BTWin (0 : Q) w where
  toFun U := ⟨⟨Q.lift U, by simpa using Q.shift_le_lift U, Q.lift_le_shift w.property.le U⟩⟩
  invFun y := Q.cut _ _ y.val.val
  left_inv := Q.cut_lift
  right_inv y := BTWin.ext (Q.lift_cut_of_mem (by simpa using y.val.lower) y.val.upper)
  map_rel_iff' := Q.lift_le

@[simp]
theorem val_win (w : PosReal) (U : Sb (X 0 w)) : (Q.win w U).val.val = Q.lift U := rfl

theorem len_win (w : PosReal) (U : Sb (X 0 w)) :
    w.val * rk (Q.win w U) = rk U := by
  rw [BTWin.len_eq, val_win, Q.rk_lift, Q.rk_zero, sub_zero, mul_zero, zero_add]

theorem len_win_symm (w : PosReal) (y : BTWin (0 : Q) w) :
    rk ((Q.win w).symm y) = w.val * rk y := by
  rw [← Q.len_win w, OrderIso.apply_symm_apply]

theorem win_cut (w : PosReal) (x : Q) : Q.win w (Q.cut _ _ x) = BTWin.clip 0 w x := by
  apply BTWin.ext
  rw [val_win, Q.lift_cut, BTWin.val_val_clip, shift_zero]

theorem layer_win_eq_iff {w v : PosReal} (h : Fits w a v) (U : Sb (X 0 w)) (V : Sb (X 0 v)) :
    BTWin.layer a v (Q.win w U) = Q.win v V ↔
      (X.ch 0 (v.val+a) (0+a) (v.val+a)).push ((X.ch _ _ _ _).pull U) = c.move a V := by
  have hl : 0 ≤ 0+a := by simpa using h.nonneg
  have hm : 0+a ≤ v.val+a := by simpa using v.property.le
  have hr : v.val+a ≤ w := by rw [add_comm]; exact h.end_le
  rw [← Q.cut_lift_of_le hl hm hr, ← Q.lift_inj.eq_iff, Q.lift_move, Q.lift_cut]
  have H : Function.Injective (fun y : BTWin (0 : Q) v => BT.shift y.val.val a) :=
    fun _ _ he => BTWin.ext ((shiftIso _ a).injective he)
  rw [← H.eq_iff, BTWin.layer]
  simp only [val_win, BTWin.val_val_clip, shift_sup, shift_inf, shift_shift,
    neg_add_cancel, shift_zero, zero_add]

end OAI.NumberTheory.Langlands.Win.Room
