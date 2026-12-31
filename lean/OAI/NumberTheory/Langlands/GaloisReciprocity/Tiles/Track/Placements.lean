module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Schedule
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Road
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Range

/-!
# Placements in a round
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open Logic.Langlands.Pulse Real

section
variable {t : Ticket} {M : Mission} {d : ℕ}

lemma Ticket.z_nonneg : 0 ≤ t.z := by
  have : 1 ≤ (t.p.val:ℝ) := by exact_mod_cast t.p.property.one_lt.le
  exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg this)

private structure Pose (H : ℝ) (b : Band) : Prop where
  good : b.Good
  width : b.w = 1/10
  fit : -H ≤ b.t ∧ b.t+b.w ≤ H ∧ |log b.m| ≤ H

variable (v : t.Valid M d) (h : 1 ≤ t.Δ)

include h

private lemma genuine : (stops t.T).Valid :=
  ⟨one_le_exp (show 0 ≤ t.Δ / 8 by linarith),show 0 < (1:ℝ)/10 by norm_num,le_refl _⟩

include v

private lemma start : Pose (2*t.T) ((stops t.T).left t.z) := by
  refine ⟨(genuine h).left _,rfl,?_⟩
  change _ ≤ -t.z ∧ -t.z + 1/10 ≤ _ ∧ |log (exp t.z * exp (t.Δ / 8))| ≤ _
  rw [← exp_add,log_exp,abs_le]
  have := Ticket.z_nonneg (t:=t)
  have := v.shot.2
  have := v.span.trans v.range
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

private lemma right : Pose (2*t.span) (stops t.T).right := by
  refine ⟨Stops.right_good _,rfl,?_⟩
  simp only [Stops.right,log_one,abs_zero]
  have := v.span
  exact ⟨by linarith,by linarith,by linarith⟩

private lemma reel_pose {b : Band}
    (hb : (t.arena M d).Base b ∨ (t.arena M d).Top b) :
    Pose (2*t.span) b := by
  have := v.span
  rcases hb with ⟨a,x,rfl⟩|⟨a,x,rfl⟩|rfl
  · refine ⟨(genuine h).low _,rfl,?_⟩
    have := abs_le.mp (show |a| ≤ t.span from x)
    change _ ≤ a ∧ a+1/10 ≤ _ ∧ |log (exp (-a) * exp (t.Δ/8)^(-2:ℤ))| ≤ _
    rw [log_mul (by positivity) (by positivity),log_zpow,log_exp,log_exp, abs_le]
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨(genuine h).high _,rfl,?_⟩
    have := abs_le.mp (show |a| ≤ t.span from x)
    change _ ≤ a ∧ a+1/10 ≤ _ ∧ |log (exp (t.Δ/8)^2)| ≤ _
    rw [log_pow,log_exp,abs_le]
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨(genuine h).shim,rfl,?_⟩
    change _ ≤ 1 ∧ 1+1/10 ≤ _ ∧ |log (exp (t.Δ/8))⁻¹| ≤ _
    rw [log_inv,log_exp,abs_le]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end

variable [Scope] [Clock] {M : Mission} {d : ℕ} {t : ∀ [Tick], Ticket}
  {shallow : Prop} {κ : HR}

private lemma places {H : ∀ [Tick], ℝ} {b : ∀ [Tick], Band}
    (h : Often (Pose H b)) : Docked H b where
  good := by pulse [h] with h; exact h.good
  width := by
    convert (limited_std (1/10:ℝ)⁻¹).moderate using 1; pulse [h] with h; rw [h.width]
  pose := by pulse [h] with h; exact h.fit

namespace Round

open Analysis.Langlands

variable (r : Round M d t shallow κ)
include r

lemma stride : Huge (glim t.Δ) := stride_huge r.time

lemma one_stride : Often (1 ≤ t.Δ) := by pulse [limited_one.lt r.stride] with v; exact v.le

lemma placed_left : Docked (2*t.T) (t.arena M d).start := by
  apply places; pulse [r.valid,r.one_stride]; exact start

lemma placed_right : Docked (2*t.span) (t.arena M d).right := by
  apply places; pulse [r.valid,r.one_stride]; exact right

lemma placed_low {b : ∀ [Tick], Band} (hb : Often ((t.arena M d).Base b)) :
    Docked (2*t.span) b := by
  apply places; pulse [r.valid,r.one_stride,hb] with v h hb; exact reel_pose v h (.inl hb)

lemma placed_high {b : ∀ [Tick], Band} (hb : Often ((t.arena M d).Top b)) :
    Docked (2*t.span) b := by
  apply places; pulse [r.valid,r.one_stride,hb] with v h hb; exact reel_pose v h (.inr hb)

variable {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}

lemma clear (w : World L P) : Clear (t.arena M d) L.toMill t.Δ where
  threshold := by
    pulse [(w.threshold.add limited_one).lt r.stride] with h
    exact h.le
  tall := by
    pulse [r.one_stride] with h
    change exp (t.Δ/8)^5 ≤ _
    rw [← exp_nat_mul,exp_le_exp]; push_cast; linarith
  good := by
    pulse [w.valid,wide_good w.good r.stride] with v g
    exact fun p hp => v.good _ (g _ hp)

lemma aim (w : World L P) (n : Often (M.value d t.p t.j ≠ 0)) :
    Aim (t.arena M d) L.toMill t.shot where
  loaded := {
    valid := by pulse [r.one_stride]; exact genuine
    tall := by
      change Negligible _ (glim (stops t.T).P⁻¹)
      rw [glim_inv,negligible_inv r.tall.ltO.ne_zero]
      exact r.tall.not_moderate }
  gap := by pulse; exact Ticket.z_nonneg
  side := by pulse; rfl
  shot := by
    pulse [w.valid,r.valid,n] with w r n
    exact ⟨w.good _ (M.of_value_ne n).1,r.shot.1⟩
  district := by
    pulse [w.valid,r.valid,n] with w r n
    exact w.plus r.shot.1 n
  eq := by pulse; rfl

end Round
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
