module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clean
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Block

/-!
# Quotient blocks of meromorphic step transitions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {s : Step n E} {t : Tag p K}
  {X Y : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}
  {f f' f'' : Gauge n E (MF p K)} {g g' : s.Edge t.mer} {b c : ℝ}

namespace Edge

variable (s t) in
/-- The two quotient blocks evaluated at the tag. -/
def notes (e : E) (hi : Bool) :
    s.Edge t.mer →* Matrix (s.BlockIdx e hi) (s.BlockIdx e hi) (Untilt t.primitive) :=
  Edge.toBlock t.theta (show t.theta t.mer = 0 from t.theta_alpha) e hi

lemma notes_apply (g : s.Edge t.mer) (e : E) (hi : Bool) (i j : s.BlockIdx e hi) :
    notes s t e hi g i j = t.theta (Gauge.matrix g.src e i.val j.val) := rfl

lemma notes_det (g : s.Edge t.mer) (e : E) (hi : Bool) :
    (notes s t e hi g).det = t.theta (s.block e hi (Gauge.matrix g.src)).det :=
  (t.theta.map_det _).symm

lemma notes_det_ne (g : s.Edge t.mer) (e : E) (hi : Bool) :
    (notes s t e hi g).det ≠ 0 :=
  ((Group.isUnit g).map (Matrix.detMonoidHom.comp (notes s t e hi))).ne_zero

def pitch (g : s.Edge t.mer) (e : E) (hi : Bool) : ℝ :=
  -Real.log ‖(notes s t e hi g).det‖

lemma pitch_mul (g g' : s.Edge t.mer) (e : E) (hi : Bool) :
    pitch (g * g') e hi = pitch g e hi + pitch g' e hi := by
  unfold pitch
  rw [map_mul, Matrix.det_mul, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr (notes_det_ne _ _ _)) (norm_ne_zero_iff.mpr (notes_det_ne _ _ _)), neg_add]

lemma pitch_one (e : E) (hi : Bool) :
    pitch (1 : s.Edge t.mer) e hi = 0 := by simp [pitch]

lemma pitch_inv (g : s.Edge t.mer) (e : E) (hi : Bool) :
    pitch g⁻¹ e hi = -pitch g e hi := by
  rw [eq_neg_iff_add_eq_zero, ← pitch_mul, inv_mul_cancel, pitch_one]

lemma pitch_sum (g : s.Edge t.mer) (e : E) :
    pitch g e true + pitch g e false = -Real.log ‖t.theta (Gauge.matrix g.src e).det‖ := by
  unfold pitch
  rw [g.across.map_det _ t.theta_alpha, ← notes_det, ← notes_det, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr (notes_det_ne _ _ _)) (norm_ne_zero_iff.mpr (notes_det_ne _ _ _))]
  rw [neg_add]

lemma pitch_sum_zero (h : g.src.Balanced) (e : E) :
    pitch g e true + pitch g e false = 0 := by
  have key {g : s.Edge t.mer} (h : g.src.Balanced) :
      0 ≤ pitch g e true + pitch g e false := by
    rw [pitch_sum]
    exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _)
      ((t.norm_theta_le _).trans (h.1 e)))
  refine le_antisymm ?_ (key h)
  rw [← neg_nonneg, neg_add, ← pitch_inv, ← pitch_inv]
  exact key (by rw [map_inv]; exact h.inv)

structure Thin (g : s.Edge t.mer) (b : ℝ) : Prop where
  le : ∀ e hi i j, ‖notes s t e hi g i j‖ ≤ Real.exp b
  inv_le : ∀ e hi i j, ‖notes s t e hi g⁻¹ i j‖ ≤ Real.exp b

lemma thin_of_pole (h : g.src.Pole b) : Thin g b :=
  ⟨fun _ _ _ _ => (t.norm_theta_le _).trans (h.1 ..),
    fun _ _ _ _ => (t.norm_theta_le _).trans (by rw [map_inv]; exact h.2 ..)⟩

namespace Thin

lemma inv (h : Thin g b) : Thin g⁻¹ b := ⟨h.2, by rw [inv_inv]; exact h.1⟩

lemma mono (h : Thin g b) (le : b ≤ c) : Thin g c :=
  ⟨fun _ _ _ _ => (h.1 ..).trans (Real.exp_le_exp.mpr le),
    fun _ _ _ _ => (h.2 ..).trans (Real.exp_le_exp.mpr le)⟩

lemma pitch_le_card (h : Thin g b) (e : E) (hi : Bool) :
    |pitch g e hi| ≤ Fintype.card (s.BlockIdx e hi) * b := by
  have key {g : s.Edge t.mer} (h : Thin g b) :
      -(Fintype.card (s.BlockIdx e hi) * b) ≤ pitch g e hi :=
    neg_le_neg ((Real.log_le_iff_le_exp (norm_pos_iff.mpr (notes_det_ne _ _ _))).mpr
      (Gauge.norm_det_le _ (h.1 e hi)))
  exact abs_le.mpr ⟨key h, by rw [← neg_le_neg_iff, ← pitch_inv]; exact key h.inv⟩

lemma pitch_le (h : Thin g b) (hb : 0 ≤ b) (e : E) (hi : Bool) :
    |pitch g e hi| ≤ n*b :=
  (h.pitch_le_card e hi).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((Fintype.card_subtype_le _).trans (Fintype.card_fin _).le)) hb)

lemma mul (h : Thin g b) (h' : Thin g' c) : Thin (g*g') (b+c) := by
  have key {g g' : s.Edge t.mer} {b c} (h : Thin g b) (h' : Thin g' c)
      (e hi i j) : ‖notes s t e hi (g*g') i j‖ ≤ Real.exp (b+c) := by
    rw [map_mul, Matrix.mul_apply]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le
    intro k _
    rw [Real.exp_add, norm_mul]
    exact mul_le_mul (h.1 ..) (h'.1 ..) (norm_nonneg _) (Real.exp_pos _).le
  exact ⟨key h h', by rw [mul_inv_rev, add_comm]; exact key h'.inv h.inv⟩

end Thin
end Edge
end OAI.NumberTheory.Langlands.LatticeModifications.Step
