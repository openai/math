module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Crystal.Patrol
public import OAI.NumberTheory.RankCircuits.Crystal.Whirl
public import OAI.NumberTheory.RankCircuits.Harp.DrivePerm

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

open Crystal.Deck

section Sharp
variable [z.Ukulele]

/-- Real shear, Sharp. -/
def slam (a : Duet) (k : ℤˢ) := z.permActor (rivet z.E a k)

@[legal] theorem legal_slam : Legal z.slam := by unfold slam; legal
end Sharp

@[internal] def chaseR {E : EC.Env} (a : Duet) : Rally E := opack (chase a)
@[internal] def latchR {E : EC.Env} (a : Duet) (k : ℤˢ) : Rally E := opack (latch a k)

@[legal] theorem legal_chaseR (E) : Legal (@chaseR E) :=
  (show IsInternal (@chaseR E) from by is_internal).legal

@[legal] theorem legal_latchR (E) : Legal (@latchR E) := by
  legal_intro I a ha k hk
  obtain ⟨a,rfl⟩ := ha.internal
  obtain ⟨k,rfl⟩ := hk.internal
  exact plot_iff_legal.mpr
    (show IsInternal (fun i => @latchR E (a i) (k i)) from by is_internal).legal

variable [PlaceAPI]

/-- Push by inverse Froben on the horizontal row. -/
def fChase (s : Slot) (a : Duet) := z.rally s (chaseR a)

def poolSlam (s : Slot) (a : Duet) (k : ℤˢ) := z.poolPerm s (rivet z.E a k)

def lunge (s : Slot) (a : Duet) (k : ℤˢ) := z.rally s (latchR a k)

open Classical in
/-- Spatial push for Deck angle θ; `b` chooses remote (true) vs real (false). -/
def thrust (s : Slot) (a : Duet) (b : Hy Bool) (θ : ℝˢ) :=
  if b = std true then z.lunge s a (shearAmount s.a θ)
  else z.poolSlam s a (shearAmount anchorFreq θ)

@[legal] theorem legal_fChase : Legal z.fChase := by unfold fChase; legal
@[legal] theorem legal_poolSlam : Legal z.poolSlam := by unfold poolSlam; legal
@[legal] theorem legal_lunge : Legal z.lunge := by unfold lunge; legal
@[legal] theorem legal_thrust : Legal z.thrust := by unfold thrust; legal

@[simp] lemma thrust_real (s a θ) :
    z.thrust s a (std false) θ = z.poolSlam s a (shearAmount anchorFreq θ) := by
  rw [thrust,ite_eq_right]
  standardize; decide

@[simp] lemma thrust_remote (s a θ) :
    z.thrust s a (std true) θ = z.lunge s a (shearAmount s.a θ) := by
  rw [thrust,ite_eq_left rfl]

variable {s : Slot} (l : Low s)
include l

lemma sticker_fChase (a) : z.Sticker (z.fChase s a) (chase a) := by
  unfold fChase
  convert z.sticker_rally l (chaseR a) using 1
  funext i; standardize; rfl

lemma sticker_poolSlam (a k) : z.Sticker (z.poolSlam s a k) (fun _ => rivet z.E a k) :=
  z.sticker_poolPerm l _

lemma sticker_lunge (a k) : z.Sticker (z.lunge s a k) (latch a k) := by
  unfold lunge
  convert z.sticker_rally l (latchR a k) using 1
  funext i; standardize; rfl

lemma fChase_slot {a b} (h : duetRow a 0 = duetRow b 0) :
    z.fChase s a = z.fChase s b :=
  (z.sticker_fChase l a).eq (z.sticker_fChase l b) fun _ _ => chase_slot h _

lemma lunge_chase (a k) :
    z.lunge s a k * z.fChase s a = z.fChase s a * z.poolSlam s a k :=
  ((z.sticker_lunge l a k).mul (z.sticker_fChase l a)).eq
    ((z.sticker_fChase l a).mul (z.sticker_poolSlam l a k))
    fun _ _ => latch_chase ..

lemma poolSlam_add (a k j) :
    z.poolSlam s a (k+j) = z.poolSlam s a k * z.poolSlam s a j :=
  (z.sticker_poolSlam l a _).eq ((z.sticker_poolSlam l a k).mul (z.sticker_poolSlam l a j))
    fun _ _ => rivet_add ..

lemma poolSlam_zero (a) : z.poolSlam s a 0 = 1 :=
  (z.sticker_poolSlam l a _).eq (z.sticker_one l) fun _ _ => rivet_zero ..

lemma lunge_add (a k j) : z.lunge s a (k+j) = z.lunge s a k * z.lunge s a j := by
  refine mul_right_cancel (b := z.fChase s a) ?_
  rw [z.lunge_chase l,mul_assoc,z.lunge_chase l,← mul_assoc (z.lunge ..),z.lunge_chase l,
    z.poolSlam_add l,mul_assoc]

lemma thrust_zero (a b) : z.thrust s a b 0 = 1 := by
  unfold thrust; rw [shearAmount_zero,shearAmount_zero,z.poolSlam_zero l]
  split
  · refine mul_right_cancel (b := z.fChase s a) ?_
    rw [z.lunge_chase l,z.poolSlam_zero l, mul_one,one_mul]
  · rfl

lemma fChase_motion (a m) : Commute (z.fChase s a) (z.poolMotion s m) :=
  (z.sticker_fChase l a).commute (z.sticker_poolMotion l m) fun _ _ => spiral_move ..

lemma lunge_motion (a k m) : Commute (z.lunge s a k) (z.poolMotion s m) :=
  (z.sticker_lunge l a k).commute (z.sticker_poolMotion l m) fun _ _ => spiral_move ..

lemma poolSlam_motion (a k m) : Commute (z.poolSlam s a k) (z.poolMotion s m) :=
  (z.sticker_poolSlam l a k).commute (z.sticker_poolMotion l m) fun _ _ => spiral_move ..

lemma thrust_motion (a b θ m) : Commute (z.thrust s a b θ) (z.poolMotion s m) := by
  unfold thrust; split
  · exact z.lunge_motion l ..
  · exact z.poolSlam_motion l ..

end OAI.NumberTheory.RankCircuits.Archive
