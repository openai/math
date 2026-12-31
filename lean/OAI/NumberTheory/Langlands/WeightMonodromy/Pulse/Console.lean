module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Desk
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Hear
public import OAI.NumberTheory.Langlands.WeightMonodromy.Step

/-!
# Basic desk operations
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField MT Filter
variable {W : Web} {K : GField} {S : Desk W K}
  {I J : Band K.G} {H : ℝ} {n : ℕ}

lemma box_le_ramp (S : Desk W K) (J : Band K.G) (hn : 1 ≤ n) (H) :
    S.box J 1 H ≤ S.ramp J n H := by
  intro i
  simpa only [Slots.slope_zero (by omega : n ≠ 0)] using!
    (Slots.le_step (S := S.s i) (s := Set.univ) (J := J)
      (t := Slots.slope n H) (i := 0) hn)

lemma ramp_one (S : Desk W K) (J : Band K.G) (H) :
    S.ramp J 1 H = S.box J 1 H := by
  funext i
  simp [Desk.ramp, Desk.box, Slots.ramp, Slots.step, Slots.slope]

namespace Desk.Ready

variable (h : S.Ready)
include h

lemma ramp_bound (J : Band K.G) (n) (hH : 0 ≤ H) (i) :
    (S.ramp J n H i).Bound H := (h.active i).ramp_bound _ _ _ hH

lemma ramp_le_box (J : Band K.G) (n) (hH : 0 ≤ H) :
    S.ramp J n H ≤ S.box J n H :=
  fun i => (h.active i).ramp_le_box _ _ _ hH

lemma ramp_mono (hle : I ≤ J) (n H) :
    S.ramp I n H ≤ S.ramp J n H :=
  fun i => (h.active i).step_mono hle (Eventually.of_forall fun _ => le_rfl) le_rfl
    (fun _ _ => le_rfl)

lemma box_bound (J : Band K.G) (n) (hH : 0 ≤ H) (i) :
    (S.box J n H i).Bound H := by
  simpa only [max_eq_left hH] using (h.active i).box_bound J Set.univ n H

lemma box_fee (J : Band K.G) (n) (hH : 0 ≤ H) (i) :
    (S.box J n H i).fee W.δ = J.mass * n * chi W.δ H := by
  rw [Desk.box, Echo.fee, (h.active i).box_len, (h.active i).box_sq,
    max_eq_left hH, MeasureTheory.probReal_univ, chi]
  ring

lemma marker_fee (J : Band K.G) (hH : 0 ≤ H) (i) :
    (S.box J 1 H i).fee W.δ = J.mass * chi W.δ H := by
  rw [h.box_fee _ _ hH, Nat.cast_one, mul_one]

lemma ramp_mul (J : Band K.G) (n H i) (x : 𝓞 K) :
    ((S.ramp J n H i).pull (AddMonoidHom.mulLeft x)) ≤ S.ramp J n H i :=
  (h.active i).step_mul ..

lemma box_fits (hJ : J.span ≤ W.L) (n H) :
    (S.box J n H W.z).Fits (redAdd K W.p n) := by
  have hb : J.span ≤ ((1:ℕ):ℝ) * Real.log (W.p:ℕ) := by
    simpa only [Nat.cast_one, one_mul] using! hJ
  have ht := h.zoomFits Set.univ n H hb
  exact Eq.mp (congrArg (fun a => (S.box J n H W.z).Fits (redAdd K W.p a)) (one_mul n)) ht

variable [FineWeb W]

lemma box_depth (hJ : J.span ≤ W.L) (n) (hH : 0 ≤ H) :
    S.box J n H W.z ≤ depth (W.B W.z) K W.p n H :=
  (h.box_fits hJ n H).le_tap (h.box_bound _ _ hH _)

lemma ramp_depth (hJ : J.span ≤ W.L) (n) (hH : 0 ≤ H) :
    S.ramp J n H W.z ≤ depth (W.B W.z) K W.p n H :=
  le_trans (h.ramp_le_box _ _ hH _) (h.box_depth hJ n hH)

lemma shift {i} {M : Model (W.B i)} {x : Ω → 𝓞 K}
    (hx : M.Ear (S.ramp J n H i) x) (j : ℕ) :
    M.Ear (S.ramp J n H i) ((W.p : Ω → 𝓞 K)^j * x) := by
  have e : (W.p : Ω → 𝓞 K)^j * x =
      fun a => AddMonoidHom.mulLeft ((W.p : 𝓞 K)^j) (x a) :=
    funext fun a => by simp [Pi.natCast_apply]
  rw [e]
  exact hx.map (h.ramp_mul ..)

lemma overlay_marker (hJ : J.span ≤ W.L) {a : ℝ} (ha : 0 ≤ a) (he : a ≤ H) :
    (S.box J 1 H W.z ⊔ depth (W.B W.z) K W.p 1 a).fee W.δ =
      bill W K a 1 + J.mass * (chi W.δ H - chi W.δ a) := by
  have hH := ha.trans he
  have b := h.box_bound J 1 hH W.z
  have t := (Echo.Bound.lit_univ (B := W.B W.z) b).facts.overlay
    (h.box_fits hJ 1 H) ha W.δ
  have lamp : Echo.lamp (W.B W.z) (redAdd K W.p 1) Set.univ a =
      depth (W.B W.z) K W.p 1 a :=
    (Echo.lamp_facts _ _ MeasurableSet.univ ha).tap rfl
  have tr : (S.box J 1 H W.z).trim a = S.box J 1 a W.z := by
    simp only [Desk.box, (h.active W.z).box_trim _ _ _ _ ha, min_eq_right he]
  rw [lamp, depth_bill _ ha, tr, h.marker_fee _ hH, h.marker_fee _ ha,
    ← mul_sub] at t
  exact t

end Desk.Ready
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
