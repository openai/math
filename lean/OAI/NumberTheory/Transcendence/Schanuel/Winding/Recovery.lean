module

public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Error
public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Support
public import OAI.NumberTheory.Transcendence.Schanuel.Disk.Maximum
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorMaps

/-!
# Finishing the center recovery estimate

We give three applications of the maximum principle:

1. Find a point attaining at least central volume for a feed.
2. Keep wrapped tail below a fixed thermal bound.
3. Lower-bound volume by center volume for a lower-bounded landing of the
   triangular part at one. This applies in particular to meets of such landings.

Then the two-radius comparison follows by dropping the wrap in sufficiently
protected windows to construct the landings.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding
open Presentation Batch Circuit Disk Window ShiftedLattice Filter Metric Matrix
open scoped Kronecker

section

variable {ι : Type} {W : Env ι} [Sound] [HasCellAction] {X Y : ThermalReg W.thermalScale}
variable {n : ι → ℕ} [∀ i, NeZero (n i)] {S : Pad W X}
variable {z : ι → ℂ} {t : ℝ}

/-- High volume possible facing the positive axis. -/
lemma obtain_peak (S : Pad W X) (ht : 0 < t)
    (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop) :
    ∃ z, Peak n S t z := by
  obtain ⟨z,hz,v⟩ := (feed n S).vol_max
    (fun _ => Real.exp_pos _) (fun _ => (radius_lt ht).le)
  exact Peak.of_radius ht hc hn hz (v 0 (fun _ => by simp [Real.exp_nonneg]))

section
omit [Sound] [HasCellAction]

/-- On circle. -/
def Rim (z : ι → ℂ) : Prop := ∀ i, ‖z i‖ = 1

lemma Rim.live (h : Rim z) : Live z := fun i => (h i).le

lemma Rim.ne (h : Rim z) (i) : z i ≠ 0 :=
  norm_ne_zero_iff.mp ((h i).trans_ne one_ne_zero)

lemma Rim.inv (h : Rim z) : Rim z⁻¹ := by
  intro i
  rw [Pi.inv_apply, norm_inv, h, inv_one]

lemma twist_unitary {c : ℂ} (h : ‖c‖ = 1) (q : ℕ) :
    twist q c * (twist q c)ᴴ = 1 := by
  rw [twist, diagonal_conjTranspose, diagonal_mul_diagonal]
  simp [← mul_pow, Complex.mul_conj', h]

lemma Live.twist_fare (h : Live z) (n : ι → ℕ) (w : ThermalScale ι) :
    Fare w (fun i => twist (n i) (z i)) 0 :=
  .of_bdd (.of_forall fun i => norm_twist_le_one (h i))

end

/-! ### A volume maximum principle with floor -/

omit [HasCellAction] in
/-- Analytic matrices, pushing `x` to `y` at center; suppose at each
circle point the image fits in a cell also containing a fixed floor
and of volume ≤ v. Then center has volume ≤ v. -/
lemma vol_max_floor
    {M : ∀ i, ℂ → Matrix (Y i) (X i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 1))
    {x : Cell W X} {y : Cell W Y} {v : ℝ}
    (center : Pushes x y (fun i => M i 0))
    (a : Cell W Y)
    (bd : ∀ z : ι → ℂ, Rim z →
      ∃ b, Sends x b (fun i => M i (z i)) ∧ a ≤ b ∧ vol b ≤ v) :
    vol y ≤ v := by
  obtain ⟨z,hz,k⟩ := max_merge (fun _ => one_pos) (x.val.rescale center.peer.fits) a.val hd
  obtain ⟨b,s,ab,hb⟩ := bd z hz
  apply le_trans _ hb
  rw [← liftH_le (H := RealGerm W.U), Cell.liftH_vol, Cell.liftH_vol]
  have R := k 0 live_zero
  refine le_trans ?_ (R.trans (vol_mono (Lat.merge_le.mpr ⟨s.arrow, ab⟩)))
  rw [← center.push]
  exact vol_mono (Lat.push_le.mpr (Lat.merge_le.mp le_rfl).1)

variable [HasInterchange]

lemma motif_shift {m : ι → ℕ} [∀ i, NeZero (m i)]
    (p : ComparableDims W.thermalScale (rack n) (rack m))
    {M : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℂ}
    {r : ℝ} (f : Fare W M r) (x : Cell W X) :
    Sends (motif n x) (shift (motif m x) r) (fun i => M i ⊗ₖ 1) :=
  sends_repeat (A := modes W n) (D := modes W m) p f x

variable (n)

lemma Live.twist_sends (h : Live z) (x : Cell W X) :
    Sends (motif n x) (motif n x) (fun i => twist (n i) (z i) ⊗ₖ 1) := by
  simpa using motif_shift (.refl _) (h.twist_fare n W) x

variable {n}

/-! ### Upper control on wrap -/

variable {F : Cell W X} {L : ℝ}

lemma core_sends (h : Box S F L) (hc : Cheap W.toPace (rack n)) (hz : Live z) :
    Sends (motif n S.x) (shift (motif n F) (2*L)) (fun i => core (S.mat i) (n i) (z i)) := by
  refine max_sends (fun _ => one_pos) (fun i => core_hol _ (S.diff_entry i)) ?_ hz
  intro w hw
  change Rim w at hw
  have a := (feed_pushes n S hw.live).sends.post (h.feed hc hw.live).1
  have b := (hw.live.twist_sends n S.x).trans a
  exact (b.trans ((hw.inv.live.twist_sends n F).shift _)).congr
    (fun i => (core_eq _ _ (hw.ne i)).symm)

lemma spill_sends (h : Box S F L) (hc : Cheap W.toPace (rack n)) (hz : Live z) :
    Sends (motif n S.x) (shift (motif n F) (2*L)) (fun i => spill (S.mat i) (n i) (z i)) := by
  refine max_sends (fun _ => one_pos) (fun i => spill_hol _ (S.diff_entry i)) ?_ hz
  intro w hw
  have a := (core_sends h hc (Rim.live hw)).sub (core_sends h hc live_zero)
  have b : Toll W (fun i => ‖(w i ^ n i)⁻¹‖) 0 := by
    simp only [norm_inv, norm_pow, hw, one_pow, inv_one]
    exact Toll.const 1
  exact (a.smul_zero b).congr fun i => by
    rw [Pi.zero_apply, core_zero, core, add_sub_cancel_left,
      inv_smul_smul₀ (pow_ne_zero _ (Rim.ne hw i))]

/-! ### Landing the triangle -/

/-- Triangular part at 1 sends into this cell. -/
def Lands (S : Pad W X) (y : Cell W (modes W n ◇ X)) : Prop :=
  Sends (motif n S.x) y (fun i => triangle (S.mat i) (n i) 1)

namespace Lands

variable {y y' : Cell W (modes W n ◇ X)}

omit [HasInterchange] in
lemma inf (h : Lands S y) (k : Lands S y') : Lands S (y ⊓ y') :=
  sends_inf.mpr ⟨h,k⟩

omit [HasInterchange] in
lemma boundary (h : Lands S y) (hz : Rim z)
    {a : Cell W X} {r : ℝ} (low : shift (motif n a) r ≤ y) :
    ∃ b, Sends (motif n S.x) b (fun i => triangle (S.mat i) (n i) (z i)) ∧
      shift (motif n a) r ≤ b ∧ vol b ≤ vol y := by
  let d := MatrixIso.unitary (modes W n) _ (fun i => twist_unitary (hz i) (n i))
  have hd (A : ThermalReg W.thermalScale) (x : Cell W A) :
      run (d ⨷ idG) (motif n x) = motif n x := by
    rw [motif, run_par, run_id, ← Cell.base_eq]
    unfold d
    rw [MatrixIso.run_unitary_base]
  refine ⟨run (d ⨷ idG) y, ?_, ?_, (LatticeAction.vol_run ..).le⟩
  · have p := Cell.pushes_run (d ⨷ idG) (motif n S.x)
    rw [hd] at p
    apply p.out
    exact (Sends.trans h (Cell.pushes_run (d ⨷ idG) y).sends).congr
      fun i => (triangle_twist (S.mat i) (z i)).symm
  · have e := (LatticeAction.le_run (d ⨷ idG) ..).mpr low
    rwa [LatticeAction.run_shift, hd] at e

lemma volume (h : Lands S y) {a : Cell W X} {r : ℝ} (low : shift (motif n a) r ≤ y) :
    vol (motif n (S 0)) ≤ vol y := by
  refine vol_max_floor (fun i => triangle_hol (S.mat i)) ?_ _
    (fun _ hz => h.boundary hz low)
  simp_rw [triangle_zero]
  exact (S.pushes 0 live_zero).pack_right _

end Lands

lemma lands_of_twist {y b : Cell W (modes W n ◇ X)}
    (hz : Live z) (hne : ∀ i, z i ≠ 0)
    (h : Sends (motif n S.x) b (fun i => triangle (S.mat i) (n i) (z i)))
    (k : Sends b y (fun i => twist (n i) (z i)⁻¹ ⊗ₖ 1)) :
    Lands S y :=
  (((hz.twist_sends n S.x).trans h).trans k).congr fun i => by
    rw [triangle_twist, ← Matrix.mul_assoc, ← mul_kronecker_mul, twist_mul,
      inv_mul_cancel₀ (hne i), twist_one, Matrix.mul_one, one_kronecker_one, Matrix.one_mul]

/-! ### Discarding wrap on good windows -/

variable {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
variable {p : Fin P} {u v ε : ℝ}
local notation "N" => length P m

omit [HasInterchange] in
lemma curl_guard (wk : WidthOK W.thermalScale P m u v L ε) (gp : Good L ε p)
    (peak : Peak N S t z) (ut : u ≤ t) :
    Fare W (fun i => curl (N i) (z i) * into p (m i)) (-(4*L)) := by
  apply Fare.of_bound
  filter_upwards [wk.guard gp ut] with i hi
  apply (norm_curl_into p _ (peak.norm i) peak.pos.le).trans
  exact Real.exp_le_exp.mpr ((le_div_iff₀' (W.thermalScale.temp_pos i)).mpr
    (by rw [mul_neg]; exact neg_le_neg hi))

/-- On a good window, the uncertain tail is negligible: the triangle
really sends into the window innovation. -/
lemma scan_triangle (wk : WidthOK W.thermalScale P m u v L ε) (gp : Good L ε p)
    (h : Box S F L) (hc : Cheap W.toPace (rack N)) (peak : Peak N S t z) (ut : u ≤ t) :
    Sends (motif m S.x) (scan p (feed N S z)) (fun i => triangle (S.mat i) (m i) (z i)) := by
  have peer : ComparableDims W.thermalScale (rack m) (rack N) := (belt_peer ..).symm
  have little := motif_shift peer (curl_guard wk gp peak ut) S.x
  have tail := (spill_sends h hc peak.live).shift (-(4*L))
  rw [shift_shift, show 2*L + -(4*L) = -(2*L) by ring] at tail
  have error := ((little.trans tail).trans ((peak.live.twist_sends N F).shift _)).post
    (h.feed hc peak.live).lower
  have inc := motif_shift peer (.of_bdd (.of_forall fun i => norm_into p (m i))) S.x
  rw [shift_zero] at inc
  have main := inc.trans (feed_pushes N S peak.live).sends
  have k := (main.sub error).congr fun i => (triangle_into_eq ..).symm
  exact (scan_sends p _ k (fun _ => triangle_into_prior _ _ _ _)).congr fun _ => triangle_into ..

/-! ### Two-radius estimate -/

variable (wk : WidthOK W.thermalScale P m u v L ε)
include wk

omit [HasInterchange] in
lemma float_twist (peak : Peak N S t z) (tv : t ≤ v) :
    BoundedSurj W (rack m) (rack m) (fun i => twist (m i) (z i)⁻¹) (ε^2/L) := by
  have e i : twist (m i) (z i)⁻¹ * twist (m i) (z i) = 1 := by
    rw [twist_mul, inv_mul_cancel₀ (peak.ne_zero i), twist_one]
  refine (boundedSurj_iff e).mpr ⟨Fare.of_bound ?_, (peak.live.twist_fare m W).mono wk.fee_pos.le⟩
  filter_upwards [wk.short] with i hi
  apply (norm_twist_le_exp (by rw [norm_inv, peak.norm, radius, Real.exp_neg, inv_inv])
    peak.pos.le).trans
  refine Real.exp_le_exp.mpr ((le_div_iff₀' (W.thermalScale.temp_pos i)).mpr ?_)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left tv
    (mul_nonneg (W.thermalScale.temp_pos i).le (Nat.cast_nonneg _))).trans hi

/-- For a peak in our radii range with low excess volume, the window
adjustment gives a metric spoke; moreover the triangular part lands
inside each adjusted good innovation. -/
lemma make_spoke (h : Box S F L) (hc : Cheap W.toPace (rack N)) (peak : Peak N S t z)
    (ut : u ≤ t) (tv : t ≤ v)
    (budget : vol (feed N S z) ≤ vol (S 0) + ε^2/L) :
    ∃ I : Fin P → Cell W (modes W m ◇ X),
      Spoke (fun p => scan (m := m) (X := X) p) L ε (motif m (S 0)) (feed N S z) I ∧
      ∀ p, Good L ε p → Lands S (I p) := by
  have f := float_twist wk peak tv
  have a := (BoundedSurj.pushes (Y := modes W m) f (cellO W (modes W m))).pack_left (S 0)
  have d (p : Fin P) :=
    BoundedSurj.exists_push (Y := modes W m ◇ X) (f.kron_one X) (scan p (feed N S z))
  choose I g using d
  refine ⟨I, Spoke.of_calls scan_flag wk ?_ (fun _ => scan_repeat ..)
    (h.feed_center hc peak.live) ?_
    (fun p => ⟨call_square (g p) a, call_square a (g p)⟩), fun p gp => ?_⟩
  · rwa [vol_motif]
  · exact (LatticeAction.strip_pack_right ..).mpr f.strip_origin
  · exact lands_of_twist peak.live peak.ne_zero (scan_triangle wk gp h hc peak ut)
      (g p).sends

/-- Center recovery estimate. -/
theorem recovery_estimate [Stabilize.{1,1}] [HasSystem] [AtHeat W]
    {G : ℂ → Stable (Cell W) X} {T : ModeSeries W X} {B a : ℝ}
    (tuned : T.Tuned N ε B a)
    (tracks : Tracks G T u v L ε)
    (hp : p.val = P/2) :
    dist (Stable.pure (cellO W (modes W m)) ⊠ G 0)
      (Stable.pure (scan p (T.nil N))) ≤ 1000*ε := by
  have hc : Cheap W.toPace (rack N) := wk.mild_belt (AtHeat.temp_eq (W := W))
  have hn := wk.length_tendsto
  obtain ⟨A,b,R,D,box,lines⟩ := tracks.obtain_pad wk.one_L wk.pos
  obtain ⟨z₁,k₁⟩ := obtain_peak R wk.u_pos hc hn
  obtain ⟨z₂,k₂⟩ := obtain_peak R wk.v_pos hc hn
  obtain ⟨outer,v₁⟩ := lines.outer tracks hc hn k₁ (tuned.grid b)
  obtain ⟨inner,v₂⟩ := lines.inner tracks hc hn k₂
  obtain ⟨I,s,i⟩ := make_spoke wk box hc k₁ le_rfl wk.uv v₁
  obtain ⟨J,t,j⟩ := make_spoke wk box hc k₂ wk.uv le_rfl v₂
  have pair (q) (gq : Good L ε q) :=
    ((i q gq).inf (j q gq)).volume (le_inf (s.strip q).lower (t.strip q).lower)
  have middle : dist (scan p (adjoin (T.nil N) b)) (motif m (R 0)) ≤ 64*ε := by
    apply s.recover t scan_flag wk pair (fun _ => scan_repeat ..) inner
      (tuned.monotone_adjoin b) _ hp
    apply (dist_triangle _ (adjoin (T.cyclic N) b) _).trans
    rw [dist_adjoin]
    exact (add_le_add outer (tuned.error wk.pos wk.small hn)).trans (by linarith only [wk.pos])
  apply (lines.export_dist _).trans
  rw [← scan_adjoin]
  exact (add_le_add le_rfl middle).trans (by linarith only [wk.pos])

end

universe v

theorem Recovery.of_estimates : HasInterchange → Recovery.{v} := by
  intro k
  exact ⟨fun wk tuned tracks _ hp => recovery_estimate wk tuned tracks hp⟩

end OAI.NumberTheory.Transcendence.Schanuel.Winding
