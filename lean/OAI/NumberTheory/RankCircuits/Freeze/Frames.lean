module

public import OAI.NumberTheory.RankCircuits.Freeze.Tile
public import OAI.NumberTheory.RankCircuits.Grid.Real
public import OAI.NumberTheory.RankCircuits.HPerm
import OAI.NumberTheory.RankCircuits.Frames.Ensemble

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq
open Matrix

open scoped Matrix.Norms.Frobenius

namespace Rack
variable (r : Rack)
open Classical Frames

private theorem hasFrame (p : 0 < r.markers) :
    ∃ f : r.Tile → GL r.Marker ℝ, Ensemble f := by
  have : Nonempty r.Marker := ⟨⟨0,p⟩⟩
  exact exists_ensemble

def frame : r.Tile → GL r.Marker ℝ :=
  if p : 0 < r.markers then (r.hasFrame p).choose else fun _ => 1

private theorem frame_spec (p : 0 < r.markers) : Ensemble r.frame := by
  rw [frame,dite_eq_left p]; exact (r.hasFrame p).choose_spec

private def ShiftOk (a : GL r.Marker ℝ) (perm : Equiv.Perm r.Tile)
    (good : Set r.Tile) (u : r.Tile → GL r.Marker ℤ) : Prop :=
  (1-5*error (Fintype.card r.Marker)) * r.tileCount ≤ Nat.card good ∧
  ∀ k, if k ∈ good then
      Follows a (r.frame k) (r.frame (perm k)) (u k) ∧
      Follows a⁻¹ (r.frame (perm k)) (r.frame k) (u k)⁻¹
    else u k = 1

private theorem exists_shift (a : GL r.Marker ℝ) :
    ∃ perm good u, 0 < r.markers → |a.val.det| = 1 → ShiftOk r a perm good u := by
  by_cases h : 0 < r.markers ∧ |a.val.det| = 1
  · obtain ⟨perm,good,dens,hu⟩ := (frame_spec r h.1).2 a h.2
    change Set r.Tile at good
    change Equiv.Perm r.Tile at perm
    change ∀ k : r.Tile, k ∈ good → _ at hu
    refine ⟨perm,good,(fun k => if hk : k ∈ good then (hu k hk).choose else 1),
      fun _ _ => ⟨dens, fun k => ?_⟩⟩
    dsimp only
    by_cases hk : k ∈ good
    · rw [ite_eq_left hk,dite_eq_left hk]; exact (hu k hk).choose_spec
    · rw [ite_eq_right hk,dite_eq_right hk]
  · exact ⟨1,∅,fun _ => 1, fun p q => (h ⟨p,q⟩).elim⟩

def framePerm (a : GL r.Marker ℝ) : Equiv.Perm r.Tile :=
  (r.exists_shift a).choose
def frameGood (a : GL r.Marker ℝ) : Set r.Tile :=
  (r.exists_shift a).choose_spec.choose
def frameU (a : GL r.Marker ℝ) : r.Tile → GL r.Marker ℤ :=
  (r.exists_shift a).choose_spec.choose_spec.choose

private theorem shift_ok {a : GL r.Marker ℝ} (p : 0 < r.markers) (det : |a.val.det| = 1) :
    ShiftOk r a (r.framePerm a) (r.frameGood a) (r.frameU a) :=
  (r.exists_shift a).choose_spec.choose_spec.choose_spec p det

end Rack

@[expose] section

@[internal] def frame : Tile ⟶ᵢ HGL Marker ℝ := ★[r := rack](r.frame)

@[internal] def framePerm (a : HGL Marker ℝ) : HPerm Tile :=
  ★[r := rack](r.framePerm a)
@[internal] def frameGood (a : HGL Marker ℝ) : IPred Tile :=
  ★[r := rack](r.frameGood a)
@[internal] def frameU (a : HGL Marker ℝ) : Tile ⟶ᵢ HGL Marker ℤ :=
  ★[r := rack](r.frameU a)

/-- Decay tolerance denominator. -/
def framePrecision : ℝˢ := hexp m

end

@[scoped trop_trigger framePrecision]
theorem framePrecision_lower :
    0 < framePrecision ∧ 1 ≺ₐ[expJ 10000] framePrecision := by
  unfold framePrecision expJ
  rw [show 10000+1 = 10001 from rfl]
  exact ⟨(bigExp (by trop) (by trop)).1,expGap (by trop) (by trop) (by trop)⟩

theorem frame_bounds (k : Tile) :
    hfrob (hm (frame k)) ≤ frameRadius ∧
    hfrob (hm (frame k)⁻¹) ≤ frameRadius ∧
    1/2 ≤ |hdet (hm (frame k))| ∧ |hdet (hm (frame k))| ≤ 2 := by
  have p := markerCount_pos
  standardize with p
  have h := (Rack.frame_spec _ p).1 k
  unfold Frames.Bounded Rack.Marker at h
  rw [Fintype.card_fin] at h
  exact h

@[internal] private def ferr : ℝˢ := ★[d := markerCount](Frames.error d)
@[internal] private def fslack : ℝˢ := ★[d := markerCount](Frames.slack d)

private theorem ferr_bound : 0 ≤ ferr ∧ ferr ≤ framePrecision⁻¹ ^ 2 := by
  rw [framePrecision,←markerCount_cast]
  have l := hlog_two.1
  standardize with l
  constructor
  · exact (Frames.error_pos _).le
  · rw [Frames.error,show ∀ k : ℕ, Real.exp k = Real.exp 1 ^ k from
      fun k => by rw [←Real.exp_nat_mul,mul_one],←inv_pow,pow_right_comm]
    gcongr
    rw [one_div,inv_pow]
    apply inv_anti₀ (by positivity)
    norm_cast at l
    have a : Real.exp 1 ≤ 2*2 := by
      rw [←Real.le_log_iff_exp_le (by norm_num),Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have := pow_le_pow_left₀ (Real.exp_pos 1).le a 2
    linarith

private theorem fslack_bound : fslack ≤ framePrecision⁻¹ := by
  have : fslack = markerCount * ferr * (1 + frameRadius ^ 2) := by
    standardize; rfl
  trop [ferr_bound]

variable {a : HGL Marker ℝ}

theorem frame_volume (det : |hdet (hm a)| = 1) :
    (1 - framePrecision⁻¹) * tileCount ≤ hcard (ISub (frameGood a)) := by
  apply le_trans (b := (1 - 5*ferr) * tileCount)
  · have : (0 : ℝˢ) ≤ tileCount := by standardize; positivity
    exact mul_le_mul_of_nonneg_right (by trop [ferr_bound]) this
  · have p := markerCount_pos
    standardize with p det
    have h := (Rack.shift_ok _ p det).1
    unfold Rack.Marker at h
    rw [Fintype.card_fin] at h
    exact h

theorem frameU_bad (det : |hdet (hm a)| = 1) {k : Tile} (hk : k ∉ frameGood a) :
    frameU a k = 1 := by
  have p := markerCount_pos
  standardize with p det hk
  have h := (Rack.shift_ok _ p det).2 k
  rw [ite_eq_right] at h
  swap; exact hk
  exact h

@[expose, internal] def FrameClose (a : HGL Marker ℝ) (k k' : Tile) (u : HGL Marker ℤ) : Prop :=
  hfrob (hm (a * frame k) - hm (frame k' * hzg u)) ≤
    hfrob (hm a) * framePrecision⁻¹ ∧
  hfrob (hm (hzg u)) ≤ hfrob (hm a) * frameRadius ^ 2

theorem frameClose (det : |hdet (hm a)| = 1) {k : Tile} (hk : k ∈ frameGood a) :
    FrameClose a k (framePerm a k) (frameU a k) ∧
    FrameClose a⁻¹ (framePerm a k) k (frameU a k)⁻¹ := by
  have p := markerCount_pos
  have b := fslack_bound
  standardize with p det hk b
  have h := (Rack.shift_ok _ p det).2 k
  rw [ite_eq_left] at h
  swap; exact hk
  unfold Frames.Follows Rack.Marker at h
  rw [Fintype.card_fin] at h
  exact ⟨⟨h.1.1.trans (mul_le_mul_of_nonneg_left b (norm_nonneg _)),h.1.2⟩,
    ⟨h.2.1.trans (mul_le_mul_of_nonneg_left b (norm_nonneg _)),h.2.2⟩⟩

theorem frameU_bounds (det : |hdet (hm a)| = 1) (k : Tile) :
    hfrob (hm (hzg (frameU a k))) ≤ hfrob (hm a) * frameRadius ^ 2 + m ∧
    hfrob (hm (hzg (frameU a k)⁻¹)) ≤ hfrob (hm a⁻¹) * frameRadius ^ 2 + m := by
  by_cases hk : k ∈ frameGood a
  · have p : 0 ≤ m := by trop
    exact ⟨(frameClose det hk).1.2.trans (le_add_of_nonneg_right p),
      (frameClose det hk).2.2.trans (le_add_of_nonneg_right p)⟩
  rw [frameU_bad det hk,inv_one,show hzg (1 : HGL Marker ℤ) = 1 by standardize; simp,
    hm_one,hfrob_one]
  have b : hsqrt (hcard Marker) ≤ m := by
    rw [←markerCount_cast]
    have p := markerCount_pos
    standardize with p
    rw [Nat.card_fin]
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, le_self_pow₀ (by exact_mod_cast p) (by decide)⟩
  exact ⟨b.trans (le_add_of_nonneg_left (mul_nonneg (hfrob_nonneg _) (sq_nonneg _))),
    b.trans (le_add_of_nonneg_left (mul_nonneg (hfrob_nonneg _) (sq_nonneg _)))⟩

end OAI.NumberTheory.RankCircuits.Igneous
