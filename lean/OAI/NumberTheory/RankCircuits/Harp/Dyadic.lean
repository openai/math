/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Power
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Tilt

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Harp Dynamo Tally
set_option synthInstance.maxSize 4096

/-- A top-moderate number of doublings with top-moderate endpoint. -/
structure Span where
  n : ℕˢ
  mod : topS.Mod ((2 ^ n : ℕˢ) : ℝˢ)

namespace Span

variable (r : Span)

@[internal] def pow (n i : ℕˢ) : ℕˢ := 2 ^ min i n

@[trop_unfold] abbrev endpt : ℕˢ := 2 ^ r.n

def mul (i) := pow r.n i

lemma le : r.n ≤ r.endpt := by standardize; exact Nat.lt_two_pow_self.le

lemma n_mod : topS.Mod r.n := moderate_nat r.mod r.le

instance small : topS.Small (HFin r.n) := Scale.small_hFin r.n_mod

lemma mul_zero : r.mul 0 = 1 := by unfold mul pow; standardize; simp

lemma mul_step {i} (hi : i < r.n) : r.mul (i+1) = r.mul i + r.mul i := by
  unfold mul pow; standardize with hi
  rw [min_eq_left hi.le, min_eq_left hi,pow_succ]; simp; omega

lemma mul_n : r.mul r.n = r.endpt := by unfold mul pow; standardize; simp

lemma mul_le (i) : r.mul i ≤ r.endpt := by
  unfold mul pow
  standardize; exact Nat.pow_le_pow_right (by decide) (min_le_right ..)

lemma mul_mod (i) : topS.Mod (r.mul i) := moderate_nat r.mod (r.mul_le i)

@[legal] lemma legal_mul : Legal r.mul := by unfold mul; legal

def step (i) := topS.res (r.mul i)

@[legal] lemma legal_step : Legal r.step := by
  change Legal (fun i => topS.res' _ (r.mul_mod i))
  legal

lemma step_zero : r.step 0 = 1 := by rw [step, mul_zero]; push_cast; simp

lemma step_nonneg (i) : 0 ≤ r.step i := by unfold step; rtrop [r.mul_mod i]

lemma step_succ {i} (hi : i < r.n) : r.step (i+1) = r.step i + r.step i := by
  unfold step; rw [r.mul_step hi]; push_cast
  exact Scale.res_add (r.mul_mod i) (r.mul_mod i)

lemma step_le (i) : r.step i ≤ topS.res r.endpt := by
  unfold step
  have hi := r.mul_le i
  have : (r.mul i : ℝˢ) ≤ r.endpt := by standardize with hi; exact_mod_cast hi
  rtrop [r.mul_mod i,r.mod]

end Span

variable (z : Archive) [z.Ukulele] (r : Span)

def dyad (u : Line z.E) (a : topS.R) (i : ℕˢ) :=
  Loss.toll (z.sound (u ^ r.mul i)) (r.step i * a)

/-- Charge offset leakages through a span (excluding endpoint). -/
def dyads (u : Line z.E) (a : topS.R) :=
  Loss.rsum (fun i : HFin r.n => z.dyad r u a (hval i))

@[legal] lemma legal_dyad : Legal (z.dyad r) := by unfold dyad; legal
@[legal] lemma legal_dyads : Legal (z.dyads r) := by unfold dyads; legal

variable {u : Line z.E}

lemma span_sound (v : Vivid u) (i) :
    z.sound (u ^ r.mul i) ∈ z.sounds :=
  z.mem_sounds (v.pow (by trop [r.mul_mod i]))

lemma mute_dyad (v : Vivid u) (a i) : Loss.Mute z.sounds (z.dyad r u a i) :=
  Loss.mute_toll (z.span_sound r v i) _

lemma mute_dyads (v : Vivid u) (a) : Loss.Mute z.sounds (z.dyads r u a) :=
  Loss.Mute.rsum fun _ => z.mute_dyad r v a _

lemma part_dyad (v : Vivid u) (a) {i} (hi : i < r.n) :
    Loss.Part z.sounds (z.dyad r u a i) (z.dyads r u a) := by
  obtain ⟨fin,rfl⟩ : ∃ j : HFin r.n, hval j = i := by standardize with hi; exact ⟨⟨_,hi⟩,rfl⟩
  exact Loss.part_rsum (fun _ => z.mute_dyad r v a _) (by legal) fin

theorem dyads_pay (v : Vivid u) {a : topS.R} (nn : 0 ≤ a) (P) :
    z.dyads r u a P ≤
      topS.res r.n * (topS.res r.endpt * z.noise u P (P.shift a)) := by
  rw [dyads, Loss.rsum_apply (by legal)]
  conv_rhs => lhs; rw [← hcard_hFin r.n]
  rw [← Scale.sum_const]
  focus_sum
  intro fin
  let i := hval fin
  rw [dyad,Loss.toll_apply (mul_nonneg (r.step_nonneg _) nn)]
  have vive : Vivid (u ^ r.mul i) := v.pow (by trop [r.mul_mod i])
  have g := z.noise_pow_shift v.soft (r.mul_mod i) P a
  rw [z.noise_sound vive,Pt.owe_shift_right,zero_sub] at g
  exact g.trans (mul_le_mul_of_nonneg_right (r.step_le _) (z.noise_nonneg ..))

theorem dyads_enforce (v : Vivid u) {a c b : topS.R} (nn : 0 ≤ a)
    (far : 2*b ≤ topS.res r.endpt * a) {L}
    (part : Loss.Part z.sounds (c • z.dyads r u a) L)
    (pos : 0 < c) (big : 4*b ≤ c) (hb : 0 ≤ b) (w) {F : Pin → z.Z.Pt}
    (box : ∀ p, (F p).box b) :
    z.Transmits u (L.prox w F) ((L.prox w F).shift a) := by
  let f (i) := z.sound (u ^ r.mul i)
  have h0 : f 0 = z.sound u := by
    unfold f; rw [r.mul_zero,show u ^ (1 : ℕˢ) = u by standardize; simp]
  refine ⟨v.soft,?_⟩
  rw [z.noise_sound v,Pt.owe_shift_right,zero_sub,
    ← Loss.toll_apply nn,← h0]
  rw [← one_mul a, ← r.step_zero]
  refine Loss.enforce (S:=z.sounds)
    f (by unfold f; legal) (fun i => r.step i * a) (by legal)
    w box hb pos big r.n_mod ?_
    (fun i _ => mul_nonneg (r.step_nonneg _) nn) ?_ ?_ ?_ (by standardize; omega)
  · rwa [Span.step,r.mul_n]
  · intro i hi
    have vive : Vivid (u ^ r.mul i) := v.pow (by trop [r.mul_mod i])
    refine ⟨?_,by rw [r.step_succ hi,add_mul]⟩
    unfold f
    rw [← z.sound_mul vive vive,r.mul_step hi]
    congr 1
    standardize; exact pow_add ..
  · exact fun i _ _ j => z.sounds_comm _ j _ (z.span_sound r v i)
  · exact fun _ hi => ((z.part_dyad r v a hi).smul c).trans part

end OAI.NumberTheory.RankCircuits.Archive
