module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Bourse.Laplace
public import OAI.NumberTheory.RankCircuits.Bourse.Walk
public import OAI.NumberTheory.RankCircuits.Veil.Hidden
public import OAI.NumberTheory.RankCircuits.Lantern.Codon

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Bourse
open NSA Growth ScaleSeq Igneous Square Harp Leaf Hearth Ramp Tunnel Arena.Pt
open scoped Rack
open Cipher

@[internal] def ticket (E : EC.Env) (r : Row) (t : ℝˢ) (j : ℕˢ) :=
  due E (maskP E r t) j

theorem ticket_bounds (E : EC.Env) (r : Row) (t : ℝˢ) (j : ℕˢ) :
    0 ≤ ticket E r t j ∧ ticket E r t j ≤ Ramp.gain := due_bounds ..

open Cipher.Rotor
variable
  {z : Archive} [z.Ukulele] [z.RichHarp] [z.Printer] [z.PrinterOK] [z.Weld]
set_option linter.unusedSectionVars false

variable {r : Row} {t : ℝˢ} {X Y : z.Z.Pt} {j : ℕˢ}

structure Lock (r : Row) (t : ℝˢ) (j : ℕˢ) (Y : z.Z.Pt) : Prop where
  close : (Y.d z.mt).val ≺ Q 498
  hidden (h : j < heightN z.E (rowLevel r)) (hot : 0 < ticket z.E r t j) (i : Mask) :
    Y.Near gS (z.driveActor ((gears z.E r j h t).mat i) Y)

def Reserve (r : Row) (t : ℝˢ) (Y : z.Z.Pt) : Prop :=
  ∀ j, Lock r t j Y

theorem reserve_fired {p : Permit} {f : Fuel} {c}
    (y : z.Fired p (.burn f c) Y) (m : f.Has r t) :
    Reserve r t Y := fun j =>
  ⟨by rtrop [Archive.Node.distance_mt y.output],fun h hot i =>
    let p := gears_paid _ _ _ h _ m hot
    y.hidden p.1 (p.2 i)⟩

def stake (z : Archive) [z.Ukulele] [z.Printer] (r : Row) (j : ℕˢ) :=
  topS.res (1/Ramp.gain) • z.ray (cog z.E r j)

@[legal] theorem legal_stake (z : Archive) [z.Ukulele] [z.Printer] : Legal (stake z) := by unfold stake; legal

theorem stake_norm (h : j < heightN z.E (rowLevel r)) :
    (stake z r j).norm.val^2 =ₐ[Q 499] bitMass z.E := by
  have n := z.ray_sq (cog z.E r j) (by brief [terse_index _ _ _ h])
  rw [(cog_uniform _ _ _ h).H_eq, gem_info,← gain_sq] at n
  rw [stake,norm_smul,max_eq_left (by rtrop only)]
  let a := (topS.res (1/Ramp.gain) * (z.ray (cog z.E r j)).norm).val
  have e : Ramp.gain * a =ₐ[Q 499] (z.ray (cog z.E r j)).norm.val := by xrtrop only unfold [a]
  change a^2 =ₐ[Q 499] bitMass z.E
  xrtrop only [e,n,Ramp.gain^2*(a^2-bitMass z.E)]

theorem Lock.low (ly : Lock r t j Y) (h : j < heightN z.E (rowLevel r))
    {p : Permit} (x : z.Node p X) (fr : r ∉ p.rows) :
    Low (stake z r j) X Y (ticket z.E r t j) (bitMass z.E) := by
  intro hot
  obtain ⟨_,read,td⟩ := gears_read z.E r j h t
  have y := (gears_meter ..).pair read td ly.close (ly.hidden h hot)
  rw [gem_info] at y
  have i := z.seed_ray (cog_letter z.E r j) (by brief [terse_index _ _ _ h])
  rw [(cog_uniform _ _ _ h).H_eq, gem_info,← gain_sq] at i
  have u := x.pair_ray (fun b m => cog_stows z.E r j (by rintro rfl; exact fr m))
  have l : ticket z.E r t j * Ramp.gain * bitMass z.E ≤ₐ[Q 499]
      (X.pair (z.ray (cog z.E r j))).val - (Y.pair (z.ray (cog z.E r j))).val := by
    xrtrop only [i,y,u,pick_temp z.E r t j,
      (theta z.E (maskP z.E r t) j - temp (tau (pick z.E r t j))) * Ramp.gain * bitMass z.E] unfold [ticket,due]
  rw [stake,pair_smul,pair_smul,max_eq_left (by rtrop only)]
  xrtrop only [l]

def strip (z : Archive) [z.Ukulele] [z.Printer] (r : Row) (t u : ℝˢ) (j : ℕˢ) :=
  bet (stake z r j) (ticket z.E r t j) (ticket z.E r u j)

variable {u : ℝˢ}

private theorem spike_bound :
    0 ≤ spike (ticket z.E r t j) (ticket z.E r u j) ∧
    spike (ticket z.E r t j) (ticket z.E r u j) ≤ Ramp.gain := by
  xtrop [ticket_bounds z.E r t j,ticket_bounds z.E r u j] unfold [spike]

theorem legal_strip : Legal (strip z r t u) := by
  let c j := topS.res (spike (ticket z.E r t j) (ticket z.E r u j))
  have : Legal c := Scale.legal_res_of_mod (by legal) fun j => by
    rtrop only [spike_bound (z:=z) (r:=r) (t:=t) (u:=u) (j:=j)]
  change Legal (fun j => c j • stake z r j)
  legal

theorem strip_box : (strip z r t u j).box (topS.res (Q 1001)) := by
  refine (((z.box_ray _).smul _).smul _).mono ?_
  rtrop only [spike_bound (z:=z) (r:=r) (t:=t) (u:=u) (j:=j)]

theorem strip_cost (h : j < heightN z.E (rowLevel r)) :
    (strip z r t u j).norm ≤ topS.res (Q 10) := by
  rw [strip,bet,norm_smul]
  rtrop only [stake_norm h,spike_bound (z:=z) (r:=r) (t:=t) (u:=u) (j:=j)]

theorem strip_fixed {a : Row} {k : ℕˢ} (h : k < heightN z.E (rowLevel a))
    (v : ℝˢ) (w : r = a → k < j) (i) :
    z.driveActor ((gears z.E a k h v).mat i) (strip z r t u j) = strip z r t u j := by
  have e := (z.driveActor ((gears z.E a k h v).mat i)).embeds
  rw [strip,bet,stake,e.smul,e.smul]
  congr 2
  exact z.driveActor_enact (vivid_veil ..).audition fun _ _ m => gears_before _ _ _ _ _ w m

abbrev Roll (r : Row) (t u : ℝˢ) (Y : z.Z.Pt) (f : ℕˢ → z.Z.Pt) :=
  March Y (strip z r t u) f (heightN z.E (rowLevel r))

theorem roll (r : Row) (t u : ℝˢ) (Y : z.Z.Pt) : ∃ f, Roll r t u Y f :=
  march_exists _ _ _ (by rtrop) _ (by rtrop) (fun _ _ => strip_box) legal_strip

variable {f : ℕˢ → z.Z.Pt}

theorem Roll.lock (m : Roll r t u Y f)
    (hj : j ≤ heightN z.E (rowLevel r)) {a : Row} {v : ℝˢ} {k : ℕˢ}
    (l : Lock a v k Y) (w : r = a → k < j) :
    Lock a v k (f j) := by
  constructor
  · rtrop [l.close,d_triangle (f j) Y z.mt,
      m.distance (by rtrop) (by rtrop) (fun _ => strip_cost) hj]
  · intro h hot i
    have q := m.quiet (by rtrop) (z.driveActor ((gears z.E a k h v).mat i)) hj
      fun _ e _ => strip_fixed h v (fun t => (w t).trans_le e) i
    rtrop [l.hidden h hot i]

theorem Roll.reserve (m : Roll r t u Y f)
    {a : Row} {v : ℝˢ} (l : Reserve a v Y) (w : r ≠ a) :
    Reserve a v (f 0) :=
  fun k => m.lock (by standardize; omega) (l k) (fun t => (w t).elim)

end Bourse
end OAI.NumberTheory.RankCircuits
