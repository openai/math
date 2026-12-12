module

public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Center
public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Triangle
public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Basis

/-!
# Feeding a support to the bank of modes

Take the pad supplied by the disk theory for `Tracks`, on a register
with a spectator. Also obtain its Fourier roll-up, the feed. Record
how the feed inherits the volume-deficit estimate on a grid against
a comparison. On the outer radius use the cyclic reading; on the inner
use the repeated center.
-/

@[expose] public noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding
open Presentation Batch Circuit Disk CAT Window ShiftedLattice Filter Topology Metric

variable {ι : Type} {W : Env ι} [Sound] [HasCellAction] {A X : ThermalReg W.thermalScale}
variable (n : ι → ℕ) [∀ i, NeZero (n i)] (S : Pad W X)

abbrev Live (z : ι → ℂ) : Prop := ∀ i, ‖z i‖ ≤ 1

omit [Sound] [HasCellAction] in
lemma live_zero : Live (0 : ι → ℂ) := by simp [Live]

omit [Sound] [HasCellAction] in
lemma Live.fieldSample {z : ι → ℂ} (hz : Live z) (j : Coord n) :
    Live (fieldSample z j) :=
  fun i => (norm_fieldSample _ _ i).trans_le (hz i)

omit [HasCellAction] in
lemma boundedSurj_bank {z : ι → ℂ} (hz : Live z) :
    BoundedSurj W.thermalScale ((rack n).prod S.src) ((rack n).prod X)
      (fun i => bank (S.mat i) (n i) (z i)) S.cost :=
  boundedSurj_spin fun j => S.boundedSurj (fieldSample z j) (hz.fieldSample n j)

/-- Roll-up of a pad. -/
def feed : Pad W (modes W n ◇ X) where
  val z := takeImage _ (motif n S.x) fun i => bank (S.mat i) (n i) (z i)
  src := modes W n ◇ S.src
  x := motif n S.x
  mat i := bank (S.mat i) (n i)
  hol i a b := by
    simp_rw [bank, spin_apply, Matrix.mul_apply (N := ((dft (n i)).conjTranspose)),
      Matrix.mul_diagonal]
    apply Finset.analyticOnNhd_fun_sum
    intro j _
    exact (analyticOnNhd_const.mul ((S.hol i a.2 b.2).comp
      (analyticOnNhd_id.mul analyticOnNhd_const)
      (fun z hz => by simpa using hz))).mul analyticOnNhd_const
  cost := S.cost
  boundedSurj _ := boundedSurj_bank n S
  pushes _ hz := pushes_takeImage (boundedSurj_bank n S hz) _

lemma feed_pushes {z : ι → ℂ} (hz : Live z) :
    Pushes (motif n S.x) (feed n S z) (fun i => bank (S.mat i) (n i) (z i)) :=
  (feed n S).pushes z hz

lemma feed_grid {z : ι → ℂ} (hz : Live z) :
    Grid n (fun j => S (fieldSample z j)) (feed n S z) :=
  (Grid.constant n S.x).pushes (fun i k => S.mat i (z i * sample k))
    (fun j => S.pushes (fieldSample z j) (hz.fieldSample n j))
    (feed_pushes n S hz)

variable {n}

lemma feed_zero (hc : Cheap W.toPace (rack n)) :
    feed n S 0 = motif n (S 0) := by
  rw [← strip_zero (H := ℝ)]
  exact (feed_grid n S live_zero).strip (Grid.constant ..) hc fun j => by
    apply strip_zero.mpr
    apply congrArg
    funext i
    simp [fieldSample]

/-- Uniform thermal box for a pad. -/
def Box (S : Pad W X) (F : Cell W X) (L : ℝ) : Prop :=
  ∀ {z}, Live z → Strip (S z) F (2*L)

variable {S} {F : Cell W X} {L t ε : ℝ} {z : ι → ℂ}

lemma Box.feed (h : Box S F L) (hc : Cheap W.toPace (rack n)) :
    Box (feed n S) (motif n F) L :=
  fun hz => (feed_grid n S hz).strip (Grid.constant ..) hc fun j => h (hz.fieldSample n j)

lemma Box.feed_center (h : Box S F L) (hc : Cheap W.toPace (rack n))
    (hz : Live z) : Strip (Winding.feed n S z) (motif n (S 0)) (4*L) := by
  rw [← feed_zero S hc, show 4*L = 2*L + 2*L by ring]
  exact (h.feed hc hz).trans (h.feed hc live_zero).symm

abbrev radius (t : ℝ) := Real.exp (-t)

abbrev clipPoint (t : ℝ) (p : Circle) : ℂ := (radius t : ℂ) * p

omit [Sound] [HasCellAction] in
lemma norm_clipPoint (p : Circle) : ‖clipPoint t p‖ = radius t := by
  rw [clipPoint, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    Circle.norm_coe, mul_one]

omit [Sound] [HasCellAction] in
lemma radius_lt (ht : 0 < t) : radius t < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)

/-- Feeding faces the positive axis and attains central volume here. -/
structure Peak (n : ι → ℕ) [∀ i, NeZero (n i)] (S : Pad W X) (t : ℝ)
    (z : ι → ℂ) : Prop where
  pos : 0 < t
  norm (i : ι) : ‖z i‖ = radius t
  faces : Tendsto z W.U (𝓝 (radius t : ℂ))
  high : vol (S 0) ≤ vol (feed n S z)

lemma Peak.live (h : Peak n S t z) : Live z :=
  fun i => (h.norm i).trans_le (radius_lt h.pos).le

lemma Peak.ne_zero (h : Peak n S t z) (i) : z i ≠ 0 :=
  norm_ne_zero_iff.mp ((h.norm i).trans_ne (Real.exp_pos _).ne')

lemma Peak.of_radius (ht : 0 < t) (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop)
    (hz : ∀ i, ‖z i‖ = radius t) (hv : vol (feed n S 0) ≤ vol (feed n S z)) :
    ∃ z₁, Peak n S t z₁ := by
  obtain ⟨z₁, h₁, k, e⟩ := face_volume (S := S.val) (Y := (feed n S).val)
    (Real.exp_pos _) (fun _ h => feed_grid n S fun i => (h i).trans_le (radius_lt ht).le)
    hc hn z hz
  rw [feed_zero S hc, vol_motif, e] at hv
  exact ⟨z₁, ht, h₁, k, hv⟩

variable [Stabilize.{1,1}] [HasSystem] [AtHeat W]
local notation "𝔻" => closedBall (0 : ℂ) 1

/-- Support estimates for a disk. -/
structure Lines (S : Pad W X) (H : ℂ → Stable (Cell W) X) (L ε : ℝ) : Prop where
  hol : WHolo H 𝔻
  L_ge : 1 ≤ L
  pos : 0 < ε
  center : vol (H 0) - ε^2/(16*L) ≤ vol (S 0)
  bound {z : ι → ℂ} (hz : Live z) {ζ : ℂ} (hζ : ‖ζ‖ < 1)
    (hzζ : Tendsto z W.U (𝓝 ζ)) :
    dist (Stable.pure (S z)) (H ζ)^2 ≤ 8*L * (vol (H ζ) - vol (S z)) + ε^2/(16*L)

variable {H : ℂ → Stable (Cell W) X}

/-- Shift to extended register. -/
abbrev extendDisk {B : ThermalReg W.thermalScale} (G : ℂ → Stable (Cell W) A) (b : Cell W B)
    (ζ : ℂ) : Stable (Cell W) (A ◇ B) :=
  G ζ ⊠ Stable.pure b

theorem Tracks.obtain_pad {G : ℂ → Stable (Cell W) A} {T : ModeSeries W A} {u v : ℝ}
    (k : Tracks G T u v L ε) (hL : 1 ≤ L) (hε : 0 < ε) :
    ∃ (B : ThermalReg W.thermalScale) (b : Cell W B) (S : Pad W (A ◇ B)) (F : Cell W (A ◇ B)),
      Box S F L ∧ Lines S (extendDisk G b) L ε := by
  obtain ⟨d, hd⟩ := k.bounded
  have he : 0 < ε^2/(16*L) :=
    div_pos (sq_pos_of_pos hε) (mul_pos (by norm_num) (one_pos.trans_le hL))
  obtain ⟨B,b,S,F,f,c,h⟩ := Disk.obtain_pad k.hol hL
    (fun ζ hz => hd ζ (mem_closedBall_zero_iff.mp hz)) he
  exact ⟨B,b,S,F,fun {z} => f z, k.hol.map₂ (WHolo.const _ _) PreservesInterpolation.wMap_pack,
    hL, hε, c, fun hz => h _ hz _⟩

open MeasureTheory

lemma mean_disk (k : WHolo H 𝔻) (ht : 0 < t) :
    Continuous (fun p => vol (H (clipPoint t p))) ∧
    (∫ p, vol (H (clipPoint t p)) ∂circleMeasure) = vol (H 0) := by
  have hc := k.continuousOn.comp_continuous
    (show Continuous (clipPoint t) from continuous_const.mul continuous_subtype_val)
    (fun p => mem_closedBall_zero_iff.mpr ((norm_clipPoint p).trans_le (radius_lt ht).le))
  refine ⟨continuous_vol.comp hc, ?_⟩
  let u : C(Circle, Stable (Cell W) X) := ⟨_, hc⟩
  have hm : Set.MapsTo (fun p : ℂ => (radius t : ℂ) * p) 𝔻 𝔻 := by
    intro p hp
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (radius_lt ht).le).trans
      (mem_closedBall_zero_iff.mp hp)
  refine (vol_wCenter u).symm.trans ?_
  rw [k.center _ ⟨by fun_prop, by fun_prop⟩ hm u (fun _ => rfl), mul_zero]

namespace Lines
variable (h : Lines S H L ε)
include h

lemma L_pos : 0 < L := one_pos.trans_le h.L_ge

lemma slack : ε^2 / (16*L) ≤ ε^2 / 2 :=
  div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith only [h.L_ge])

lemma center_dist : dist (Stable.pure (S 0)) (H 0) ≤ ε := by
  apply (sq_le_sq₀ dist_nonneg h.pos.le).mp
  apply (h.bound (ζ := 0) live_zero (by simp) tendsto_const_nhds).trans
  have q := (le_div_iff₀' (mul_pos (by norm_num) h.L_pos)).mp
    (sub_le_comm.mp h.center)
  linear_combination q/2 + h.slack

lemma sample {ζ : ℂ} {x : Cell W X} (hz : Live z) (hζ : ‖ζ‖ < 1)
    (hzζ : Tendsto z W.U (𝓝 ζ)) (hx : dist (H ζ) (Stable.pure x) ≤ 2*ε) :
    dist (S z) x ^ 2 ≤ 16*L * (vol (H ζ) - vol (S z)) + 9*ε^2 := by
  have tr := dist_triangle (Stable.pure (S z)) (H ζ) (Stable.pure x)
  rw [Stable.dist_pure] at tr
  have w := pow_le_pow_left₀ dist_nonneg (tr.trans (add_le_add le_rfl hx)) 2
  linear_combination w + 2 * (h.bound hz hζ hzζ) + 2 * h.slack +
    sq_nonneg (dist (Stable.pure (S z)) (H ζ) - 2*ε)

/-- Estimate at a peak: any grid of comparison readings near enough to
the disk at the sampled phases. -/
lemma compare (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop)
    (peak : Peak n S t z)
    {x : Coord n → Cell W X} {y : Cell W (modes W n ◇ X)} (g : Grid n x y)
    (hx : ∀ j, dist (H (clipPoint t (limUnder W.U (phases n j))))
      (Stable.pure (x j)) ≤ 2*ε) :
    dist (feed n S z) y ≤ 4*ε ∧ vol (feed n S z) ≤ vol (S 0) + ε^2/L := by
  obtain ⟨cont,avg⟩ := mean_disk h.hol peak.pos
  exact (feed_grid n S peak.live).estimate g hc hn h.L_pos h.pos.le cont
    (avg.trans_le (sub_le_iff_le_add.mp h.center)) peak.high
    (fun j => h.sample (peak.live.fieldSample n j)
      ((norm_clipPoint _).trans_lt (radius_lt peak.pos))
      (tendsto_fieldSample peak.faces j) (hx j))
end Lines

/-! ## Comparisons on a disk with spectator -/

variable {B : ThermalReg W.thermalScale} {b : Cell W B} {R : Pad W (A ◇ B)}
variable {G : ℂ → Stable (Cell W) A} {T : ModeSeries W A} {u v : ℝ}

lemma Lines.inner (h : Lines R (extendDisk G b) L ε) (k : Tracks G T u v L ε)
    (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop)
    (peak : Peak n R v z) :
    dist (feed n R z) (motif n (R 0)) ≤ 4*ε ∧
    vol (feed n R z) ≤ vol (R 0) + ε^2/L := by
  refine h.compare hc hn peak (Grid.constant ..) fun j => ?_
  apply (dist_triangle _ (extendDisk G b 0) _).trans
  rw [two_mul]
  apply add_le_add
  · simp only [extendDisk, dist_pack_right]
    exact k.inner _ (norm_clipPoint _)
  · exact (dist_comm ..).trans_le h.center_dist

lemma Lines.outer (h : Lines R (extendDisk G b) L ε) (k : Tracks G T u v L ε)
    (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop)
    (peak : Peak n R u z)
    (g : Grid n (fun j => T.point (phases n j) ⊠ b) (adjoin (T.cyclic n) b)) :
    dist (feed n R z) (adjoin (T.cyclic n) b) ≤ 4*ε ∧
    vol (feed n R z) ≤ vol (R 0) + ε^2/L := by
  refine h.compare hc hn peak g fun j => ?_
  rw [Stable.pure_pack]
  refine le_trans ?_ (show ε ≤ 2*ε by linarith only [h.pos])
  rw [extendDisk, dist_pack_right]
  exact k.outer (phases n j)

/-- At arbitrary width, to recover center it suffices to recover the
repeated pad center in presence of spectator. -/
lemma Lines.export_dist (h : Lines R (extendDisk G b) L ε) (x : Cell W (modes W n ◇ A)) :
    dist (Stable.pure (cellO W (modes W n)) ⊠ G 0) (Stable.pure x) ≤
      ε + dist (adjoin x b) (motif n (R 0)) := by
  rw [← dist_pack_right _ _ (Stable.pure b), ← dist_run assocG, run_assoc,
      ← Stable.pure_pack, ← Stable.pure_run]
  apply (dist_triangle _ (Stable.pure (motif n (R 0))) _).trans
  rw [Stable.dist_pure, motif, Stable.pure_pack, dist_pack_left]
  exact add_le_add ((dist_comm ..).trans_le h.center_dist) (dist_comm ..).le

end OAI.NumberTheory.Transcendence.Schanuel.Winding
