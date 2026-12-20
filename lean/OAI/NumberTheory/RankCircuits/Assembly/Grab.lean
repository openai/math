module

public import OAI.NumberTheory.RankCircuits.Flags.Hinge

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Arena.Pt

open NSA Growth

variable {g : Scale} {A : Arena g} {V : A.Obj}
variable (X Y Z : V.Pt) (c : g.R)

def oweCut := X.owe Y 0 - X.owe Y (-max c 0)

def gap := X.oweCut Y c + Y.oweCut X c

/-- X grabs Y (radius c). Result near X. -/
def grab : V.Pt := (X.shift (-c)) ⊔ (Y ⊓ X.shift c)

@[legal] theorem legal_oweCut : Legal (@oweCut _ A) := by unfold oweCut; legal
@[legal] theorem legal_gap : Legal (@gap _ A) := by unfold gap; legal
@[legal] theorem legal_grab : Legal (@grab _ A) := by unfold grab; legal

theorem oweCut_left : X.oweCut Y c = (X ⊓ Y.shift (max c 0)).owe Y 0 := by
  unfold oweCut; flat X Y; cash

theorem oweCut_right : X.oweCut Y c = X.owe (Y ⊔ X.shift (-max c 0)) 0 := by
  unfold oweCut; flat X Y; cash

@[cash_rule rhs, trop_trigger oweCut]
theorem oweCut_nonneg : 0 ≤ X.oweCut Y c := by rw [oweCut_left]; cash

@[cash_rule rhs, trop_trigger gap]
theorem gap_nonneg : 0 ≤ X.gap Y c := by unfold gap; cash

theorem oweCut_inf : (X ⊓ Z).oweCut (Y ⊓ Z) c ≤ X.oweCut Y c := by
  rw [oweCut_left,oweCut_left]
  apply le_trans _ (owe_inf (X ⊓ Y.shift (max c 0)) Y Z le_rfl)
  apply owe_mono _ _ _ _ _ le_rfl le_rfl
  exact le_inf (le_inf (inf_le_left.trans inf_le_left)
    (inf_le_right.trans (shift_mono inf_le_left le_rfl))) (inf_le_left.trans inf_le_right)

theorem oweCut_sup : (X ⊔ Z).oweCut (Y ⊔ Z) c ≤ X.oweCut Y c := by
  rw [oweCut_right,oweCut_right]
  apply le_trans _ (owe_sup X (Y ⊔ X.shift (-max c 0)) Z le_rfl)
  apply owe_mono _ _ _ _ le_rfl _ le_rfl
  exact sup_le (sup_le (le_sup_left.trans le_sup_left)
    ((shift_mono le_sup_left le_rfl).trans le_sup_right)) (le_sup_right.trans le_sup_left)

theorem oweCut_mono {X Y Z W : V.Pt} {a b : g.R} (h : X ≤ Z) (j : W ≤ Y) (k : a ≤ b) :
    X.oweCut Y a ≤ Z.oweCut W b := by
  apply le_trans (b:=Z.oweCut Y b)
  · rw [oweCut_left,oweCut_left]
    exact owe_mono _ _ _ _ (inf_le_inf h (shift_mono le_rfl (by cash))) le_rfl le_rfl
  · rw [oweCut_right,oweCut_right]
    exact owe_mono _ _ _ _ le_rfl (sup_le_sup j le_rfl) le_rfl

theorem oweCut_eq_owe (h : X ≤ Y.shift c) : X.oweCut Y c = X.owe Y 0 := by
  unfold oweCut; flat X Y using h; cash

theorem oweCut_triangle : X.oweCut Z c ≤ X.oweCut Y c + Y.oweCut Z c := by
  rcases le_total c 0 with h|h
  · apply le_trans (b:=0) _ (by cash)
    simp [oweCut,h]
  let K := Z.shift c
  let X' := (X ⊓ K) ⊔ Z
  let Y' := (Y ⊓ K) ⊔ Z
  have m (A : V.Pt) : A.oweCut Z c = ((A ⊓ K) ⊔ Z).owe Z 0 := by
    unfold K oweCut; flat A Z; cash
  rw [m X,m Y]
  have l : X'.oweCut Y' c ≤ X.oweCut Y c := (oweCut_sup ..).trans (oweCut_inf ..)
  have d : X' ≤ Y'.shift c :=
    (sup_le inf_le_right (by unfold K; flat Z; cash : Z ≤ K)).trans (shift_mono le_sup_right le_rfl)
  rw [oweCut_eq_owe _ _ _ d] at l
  have t := X'.owe_triangle Y' Z 0 0
  rw [zero_add] at t
  exact t.trans (add_le_add l le_rfl)

theorem gap_comm : X.gap Y c = Y.gap X c := add_comm ..

theorem gap_triangle : X.gap Z c ≤ X.gap Y c + Y.gap Z c := by
  unfold gap; cash [oweCut_triangle X Y Z c, oweCut_triangle Z Y X c]

theorem gap_inf : (X ⊓ Z).gap (Y ⊓ Z) c ≤ X.gap Y c :=
  add_le_add (oweCut_inf ..) (oweCut_inf ..)

theorem gap_sup : (X ⊔ Z).gap (Y ⊔ Z) c ≤ X.gap Y c :=
  add_le_add (oweCut_sup ..) (oweCut_sup ..)

theorem gap_mono {a b : g.R} (h : a ≤ b) : X.gap Y a ≤ X.gap Y b :=
  add_le_add (oweCut_mono le_rfl le_rfl h) (oweCut_mono le_rfl le_rfl h)

theorem gap_le_d₁ : X.gap Y c ≤ X.d₁ Y := by unfold gap oweCut d₁; cash

theorem gap_mul {b : g.R} (hb : 1 ≤ b) : X.gap Y (b*c) ≤ b*X.gap Y c := by
  suffices h : ∀ X Y : V.Pt, X.oweCut Y (b*c) ≤ b*X.oweCut Y c by
    unfold gap; rw [mul_add]; exact add_le_add (h ..) (h ..)
  intro U W
  unfold oweCut; flat U W; cash

theorem gap_eq_d₁ (h : X ≤ Y.shift c) (j : Y ≤ X.shift c) : X.gap Y c = X.d₁ Y :=
  congrArg₂ (·+·) (oweCut_eq_owe _ _ _ h) (oweCut_eq_owe _ _ _ j)

theorem gap_grab (k : g.R) :
    (Z.grab X k).gap (Z.grab Y k) c ≤ X.gap Y c := by
  unfold grab
  rw [sup_comm,sup_comm (Z.shift _)]
  exact (gap_sup ..).trans (gap_inf ..)

theorem grab_le (h : 0 ≤ c) : X.grab Y c ≤ X.shift c := by unfold grab; flat X Y; cash

theorem le_grab : X.shift (-c) ≤ X.grab Y c := le_sup_left

theorem grab_close (h : 0 ≤ c) : Z.grab X c ≤ (Z.grab Y c).shift (2*c) := by
  apply (Z.grab_le _ _ h).trans
  unfold grab; flat Z Y; cash

theorem d₁_grab_gap (h : 0 ≤ c) :
    (Z.grab X c).d₁ (Z.grab Y c) ≤ X.gap Y (2*c) := by
  rw [← gap_eq_d₁ (c:=2*c) _ _ (grab_close _ _ _ _ h) (grab_close _ _ _ _ h)]
  apply gap_grab

theorem d_grab : (Z.grab X c).d (Z.grab Y c) ≤ X.d Y := by
  unfold grab
  rw [sup_comm,sup_comm (Z.shift _)]
  exact (d_sup ..).trans (d_inf ..)

theorem d_sq_le_d₁ (h : X ≤ Y.shift c) (j : Y ≤ X.shift c) :
    X.d Y ^ 2 ≤ c * X.d₁ Y := by
  flat X Y using h,j; cash

theorem d_grab_gap (h : 0 ≤ c) : (Z.grab X c).d (Z.grab Y c)^2 ≤ 2*c*X.gap Y (2*c) :=
  (d_sq_le_d₁ _ _ _ (grab_close _ _ _ _ h) (grab_close _ _ _ _ h)).trans
    (mul_le_mul_of_nonneg_left (d₁_grab_gap _ _ _ _ h) (by cash))

theorem miss_grab (h : 0 ≤ c) :
    (X.grab Y c).d Y ^ 2 = X.tail Y (-c)^2 + Y.tail X (-c)^2 := by
  unfold grab; flat X Y; cash

theorem miss₁_grab (h : 0 ≤ c) : c * (X.grab Y c).d₁ Y ≤ X.d Y ^ 2 := by
  unfold grab; flat X Y; cash
