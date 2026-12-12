module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.BandDeformation


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Circuit Filter JetCost
open scoped Topology Kronecker

open Disk MeasureTheory Metric OAI.Analysis.Harmonic
open Real (exp)

variable {ι : Type} {t : ℝ}

/-! ## A scalar localization -/

def drift (t : ℝ) := poisson (fun z => dist z 1) 0 1 (exp (-t))

private lemma back_mem (ht : 0 < t) : (exp (-t) : ℂ) ∈ ball 0 1 := by
  simpa [mem_ball, Complex.norm_exp] using ht

lemma drift_small : Tendsto drift (𝓝[>] 0) (𝓝 0) := by
  have h : (1 : ℂ) ∈ sphere 0 1 := by simp
  have k := OAI.Analysis.Harmonic.poisson.continuousOn (f := fun z => dist z 1) (by fun_prop)
    _ (sphere_subset_closedBall h)
  rw [ContinuousWithinAt, OAI.Analysis.Harmonic.poisson.of_sphere h, dist_self] at k
  refine k.comp (f := fun t => (exp (-t) : ℂ)) (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have c : Continuous fun t => (exp (-t) : ℂ) := by fun_prop
    simpa using c.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  · exact eventually_mem_nhdsWithin.mono fun _ ht => ball_subset_closedBall (back_mem ht)

def Sheltered (U : Ultrafilter ι) (t : ℝ) (f : (ι → ℂ) → ℝ) : Prop :=
  ∀ g : ι → ℂ → ℂ, (∀ i, DiffContOnCl ℂ (g i) (ball 0 1)) →
    (∀ i, ∀ z ∈ closedBall 0 1, ‖g i z‖ ≤ exp t) →
    Subm fun m : Menu U => f (fun i => g i (m.arg i))

def outer (t : ℝ) (a : ι → Circle) (i : ι) : ℂ :=
  (exp t : ℂ) * a i

lemma norm_outer (a : ι → Circle) (i) : ‖outer t a i‖ = exp t := by
  simp [outer, Complex.norm_exp]

lemma Sheltered.draw {U : Ultrafilter ι} {f : (ι → ℂ) → ℝ} (h : Sheltered U t f)
    (ht : 0 < t) (a : ι → Circle) {B C : ℝ}
    (hb : ∀ b, f (outer t b) ≤ B * dist (st U b) (st U a) + C) :
    f (fun i => a i) ≤ B * drift t + C := by
  have he := back_mem ht
  let g (i : ι) (z : ℂ) := outer t a i * discMove (exp (-t)) z
  have h₁ := h g (fun i => show DiffContOnCl ℂ (fun z => outer t a i • discMove _ z) _ from
      diffContOnCl_const.smul (OAI.Analysis.Harmonic.discMove.diffContOnCl he))
    (fun i z hz => by
      unfold g; rw [norm_mul, norm_outer]
      exact mul_le_of_le_one_right (Real.exp_pos t).le
        (mem_closedBall_zero_iff.mp (OAI.Analysis.Harmonic.discMove.maps_closedBall he hz)))
  let d := OAI.Analysis.Harmonic.discMove.circle _ he
  have h₂ (b : ι → Circle) :
      f (fun i => g i (b i)) ≤ B * dist (d (st U b)) 1 + C := by
    have e : (fun i => g i (b i)) = outer t (fun i => a i * d (b i)) := by
      funext i
      unfold g outer
      rw [mul_assoc]
      rfl
    rw [e]
    refine (hb _).trans (le_of_eq ?_)
    have s : st U (fun i => a i * d (b i)) = st U a * d (st U b) :=
      tendsto_nhds_unique (tendsto_st ..)
        ((tendsto_st ..).mul (d.continuous.continuousAt.tendsto.comp (tendsto_st ..)))
    have q (x y : Circle) : dist (x * y) x = dist y 1 := by
      change dist ((x : ℂ) * y) (x : ℂ) = dist (y : ℂ) (1 : ℂ)
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub_one, norm_mul, Circle.norm_coe, one_mul]
    rw [s, q]
  have c : Continuous (fun z => B * dist (d z) 1) := by fun_prop
  have h₃ := h₁.le_integral (c.add (continuous_const (y := C))) h₂
  have e : (fun i => g i ((Menu.mid (U := U)).arg i)) = (fun i => (a i : ℂ)) := by
    funext i
    change outer t a i * discMove _ 0 = _
    simp [outer, Complex.exp_neg, mul_right_comm _ (a i : ℂ)]
  simp only [Pi.add_apply] at h₃
  rw [e, integral_add (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const C), integral_const_mul, integral_const, probReal_univ, one_smul] at h₃
  rw [drift, OAI.Analysis.Harmonic.poisson_eq_move_avg he (by fun_prop), OAI.Analysis.Harmonic.avg_eq_integral_one]
  exact h₃

lemma Sheltered.conclude {U : Ultrafilter ι} {f : (ι → ℂ) → ℝ} (h : Sheltered U t f)
    (ht : 0 ≤ t) {v : Circle → ℝ} (hv : Continuous v) {D : ℝ}
    (hb : ∀ b : ι → Circle, f (fun i => b i) ≤ v (st U b) + D) :
    f 0 ≤ (∫ z, v z ∂OAI.Analysis.Harmonic.circleMeasure) + D := by
  have g := (h (fun _ => id) (fun _ => ⟨differentiableOn_id, continuousOn_id⟩)
    (fun _ _ hz => (mem_closedBall_zero_iff.mp hz).trans (Real.one_le_exp ht))).le_integral
    (u := fun z => v z + D) (by fun_prop) hb
  rw [integral_add (hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const D), integral_const, probReal_univ, one_smul] at g
  exact g

/-! ## Leak via two targets -/

/-- Compare CuspCoordinates.Lab.charge (here as an independent lemma). -/
lemma gap_edge {Y : Type*} [Lattice Y] [Book Y] {c a : Y} (le : c ≤ a) (y : Y) (s : ℝ) :
    gap (a ⊓ (c ⊔ shift y (-s))) c = call c y s - call a y s := by
  rw [call_eq_gap, call_eq_gap]
  set z := shift y (-s)
  calc
    _ = gap (c ⊔ z) c - gap (c ⊔ z) a := by
      rw [gap_eq_sub (le_inf le le_sup_left), gap_eq_sub le_sup_left, gap_eq_inf, inf_comm]
      abel
    _ = gap z c - gap z a := by
      rw [sup_comm, gap_sup]
      congr 1
      rw [gap, gap, sup_assoc, sup_eq_right.mpr le]

variable [Sound] {W : Env ι} {X Z : ThermalReg W.thermalScale}

private lemma via_two {G : PMat Z X} (g : Easy _ _ G)
    (R : Cell W X) {c a d : Cell W Z} (ha : c ≤ a) (hd : c ≤ d) :
    leak R c G ≤ gap (a ⊓ d) c + leak R d G + leak R a G := by
  let v := spill R c G
  have s := gap_triangle v (a ⊓ d) c
  have p := gap_inf_le v v a d
  rw [inf_idem] at p
  have q := g.gap_spill_le R c a
  have r := g.gap_spill_le R c d
  rw [gap_eq_zero.mpr ha] at q
  rw [gap_eq_zero.mpr hd] at r
  exact (vol_sub_le_gap v c).trans (by unfold v at *; linarith)

variable [HasCellAction] {p : ι → ℕ+} {B ε : ℝ}

/-- The angular part of the band argument. `B` includes smallness in `t`. -/
lemma ticket (ht : 0 < t) (hε : 0 ≤ ε) {G : (ι → ℂ) → PMat (pad X p) Z}
    {R : Cell W Z} (sh : ∀ c, Sheltered W.U t (fun z => leak R c (G z)))
    (easy : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ exp t) → Easy _ _ (G z))
    {c a : Cell W X} (le : c ≤ a) {y : Circle → Cell W X} (hy : Continuous y)
    (hb : ∀ b d, dist (y b) (y d) ≤ B * dist b d) (s : ℝ)
    (small : ∀ z : ι → Circle, Sends R (shift (copies p a) ε) (G (fun i => z i)))
    (big : ∀ z, Sends R (shift (copies p (c ⊔ shift (y (st W.U z)) (-s))) (3 * ε))
      (G (outer t z))) :
    leak R (copies p c) (G 0) ≤ (∫ z, call c (y z) s - call a (y z) s ∂OAI.Analysis.Harmonic.circleMeasure) +
      (B * drift t + 4 * ε) := by
  refine (sh _).conclude ht.le (by fun_prop) ?_
  intro z
  have g := easy (fun i => z i) (fun i => by simpa using Real.one_le_exp ht.le)
  let d w := c ⊔ shift (y (st W.U w)) (-s)
  refine (via_two g R (copies_mono p le) (copies_mono p (show c ≤ d z from le_sup_left))).trans ?_
  rw [show copies p a ⊓ copies p (d z) = copies p (a ⊓ d z) from (LatticeAction.inf_pack ..).symm,
    copies_gap, gap_edge le, add_assoc]
  refine add_le_add le_rfl ?_
  rw [show B * drift t + 4 * ε = B * drift t + 3 * ε + ε by ring]
  refine add_le_add ((sh _).draw ht z ?_) ((g.leak_le (small z)).trans ?_)
  · intro w
    refine ((easy _ (fun i => (norm_outer w i).le)).leak_le (big w)).trans ?_
    refine (gap_triangle _ (copies p (d w)) _).trans ?_
    rw [gap_eq_sub (le_shift _ (by positivity)), vol_shift, add_sub_cancel_left,
      copies_gap, add_comm]
    refine add_le_add ((gap_sup_le ..).trans ?_) le_rfl
    rw [gap_self, zero_add, gap_shift]
    exact (gap_le_dist ..).trans (hb ..)
  · rw [gap_eq_sub (le_shift _ hε), vol_shift, add_sub_cancel_left]

/-! ## Apply to a station -/

variable [Stabilize.{1,1}] [HasInterchange]
variable {S J : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [Fintype J] [DecidableEq J] [Nonempty J] {s : MeromorphicJets.Seed S J} {P : J → Port S}
  {scope : MeromorphicJets.Scope S} {k : ℕ+} {M C b R : ℝ}
  {a c : J → Cell W X} {u : J → ℝ} {f : S → Cell W X} {L : ℝ}

lemma train_shelter (hp : Span W.thermalScale p (pitch k M)) (hc : MeromorphicJets.Current s P)
    (h : Fine k M ε) (ht : 0 ≤ t) (j : J) (r : ModeBand k)
    (A : Cell W (letter X J (long k p))) (D : Cell W (pad X p)) :
    Sheltered W.U t (fun z => leak A D (train s P X p j r z)) := by
  intro g hg hz
  refine (Bright.const _).subm_leak (Bright.const _) ⟨fun m => easy_train _ _ _ _ _ _
    hp hc h ht (fun i => hz i _ (m.mem i)), fun i z =>
      train s P X p j r (fun _ => g i z) i, ?_, ?_⟩
  · exact fun i x y => (diff_train s P X p j r i x y).comp_diffContOnCl (hg i)
  · exact fun _ => .of_forall fun _ => train_point ..

/-- Data for the geometric argument at any fine station,
independent of mesh. -/
structure Trip (P : J → Port S) (f : S → Cell W X)
    (a c : J → Cell W X) (u : J → ℝ) (t M b R B L : ℝ) : Prop where
  tpos : 0 < t
  tsmall : t ≤ 1
  collar : t ≤ b
  puff : Legal (puff P t)
  speed (i) : |u i| ≤ t
  glow : Glow f (ocean P)
  disk (i) : ∀ x ∈ (P i).disk, f x = a i
  old (i) : Strip (a i) (cellO W X) R
  bound (x) : Strip (f x) (cellO W X) R
  lip (i) (z w : Circle) : dist (f ((P i).read t z)) (f ((P i).read t w)) ≤ B * dist z w
  tight (i) (x : ℝ) (hx : |x| ≤ M) : shift (c i) (-L - u i * x) ≤ a i

variable [IsSurface S] [CompactSpace S]

lemma Trip.full (h : Trip P f a c u t M b R B L)
    (σ : Station s P scope W.thermalScale (long k p) p M (pitch k M) C b R ε)
    (j : J) (z : ι → Circle) :
    Sends (page s P (long k p) a)
      (shift (copies p (f ((P j).read t (st W.U z)))) (2 * ε))
      (horn s P X p j k (outer t z)) := by
  -- For the place/read identity and wet membership, compare MeromorphicJets.Dock;
  -- here use directly DiskReturn.Ports, as in Station.rim.
  have e i : MeromorphicJets.place (P j) (outer t z i) = (P j).read t (z i) := by
    simp [outer, MeromorphicJets.place, Port.read, Port.radius_add, mul_assoc]
  have w := h.puff.width h.tpos j
  have wet i : MeromorphicJets.place (P j) (outer t z i) ∈ MeromorphicJets.wet P := by
    rw [e]
    exact ⟨w.read_bay le_rfl _, w.read_sea σ.hp ⟨h.tpos.le, le_rfl⟩ _⟩
  have lim := (w.sound.continuous_read.continuousAt.tendsto.comp (tendsto_st W.U z)).congr
    (fun i => (e i).symm)
  refine σ.horn_sends h.old j ?_ wet (h.bound _)
    (σ.sandwich wet h.old h.glow h.disk lim).1
  intro i
  rw [norm_outer]
  exact ⟨Real.one_le_exp h.tpos.le, Real.exp_le_exp.mpr h.collar⟩

lemma Trip.allowed (h : Trip P f a c u t M b R B L)
    (σ : Station s P scope W.thermalScale (long k p) p M (pitch k M) C b R ε)
    (hf : Fine k M ε) (d : Wing) (j : J) (i : Fin k) :
    Allowed s P p a (sluice M c u L) d (j,i)
      ((∫ z,
        call (sluice M c u L d (j,i)) (f ((P j).read t z)) (t * d.edge M i) -
        call (a j) (f ((P j).read t z)) (t * d.edge M i)
        ∂OAI.Analysis.Harmonic.circleMeasure) + (B * drift t + 4 * ε)) := by
  intro A hA prev
  let r : ModeBand k := ⟨d,i⟩
  rw [show sluiceRow s P X p d (j,i) = train s P X p j r 0 from (train_zero s P X p j r).symm]
  refine ticket h.tpos σ.pos.le
    (c := sluice M c u L d (j,i)) (y := fun z => f ((P j).read t z))
    (train_shelter σ.slice σ.cur hf h.tpos.le j r A)
    (fun _ => easy_train _ _ _ _ _ _ σ.slice σ.cur hf h.tpos.le)
    (a := a j) (h.tight j _ (d.abs_edge i σ.depth.pos))
    (h.glow.continuous.comp (h.puff.width h.tpos j).sound.continuous_read)
    (h.lip j) (t * r.x M) ?_ ?_
  · exact fun z => (train_inside (z := fun l => z l)
      σ.slice σ.cur hf (fun _ => by simp) a j r).pre hA
  · exact fun z => train_outside (u := u) (L := L) (c := c) (j := j)
      σ.slice hf h.tpos.le h.tsmall (norm_outer z) r
      ((le_abs_self _).trans (h.speed j)) ((h.full σ j z).pre hA)
      (fun r' => prev r'.d r'.i)

/-- The two signed-band integrands (defined also across zero,
without using a sign test for `x`). -/
def Wing.cost {Y : Type*} [Lattice Y] [Book Y]
    (d : Wing) (a c y : Y) (t u L x : ℝ) : ℝ :=
  call (shift c (-L - u * x)) y (t * x) - call a y (t * x) +
    (if d = .minus then vol (shift c (-L - u * x)) - vol a else 0)

def manifest {Y : Type*} [Lattice Y] [Book Y]
    (k : ℕ+) (a c : J → Y) (y : J → Circle → Y) (t M L : ℝ) (u : J → ℝ) : ℝ :=
  pitch k M * ∑ d : Wing, ∑ v : J × Fin k, ∫ z,
    d.cost (a v.1) (c v.1) (y v.1 z) t (u v.1) L (d.edge M v.2)
    ∂OAI.Analysis.Harmonic.circleMeasure

theorem Trip.tally_le (h : Trip P f a c u t M b R B L)
    (σ : Station s P scope W.thermalScale (long k p) p M (pitch k M) C b R ε)
    (hf : Fine k M ε) :
    tally s (widen P u) (long k p) M c - tally s P (long k p) M a ≤
      2 * Real.pi * (manifest k a c (fun j z => f ((P j).read t z)) t M L u +
        2 * (Fintype.card J * M) * (B * drift t + 5 * ε)) := by
  refine (bank σ.slice σ.cur (fun j => (h.speed j).trans h.tsmall)
    (L := L) (b := fun d v =>
      (∫ z, d.cost (a v.1) (c v.1) (f ((P v.1).read t z)) t (u v.1) L (d.edge M v.2)
        ∂OAI.Analysis.Harmonic.circleMeasure) + (B * drift t + 4 * ε)) ?_).trans ?_
  · rintro d ⟨j,i⟩
    unfold Wing.cost
    dsimp only
    rw [integral_add _ (integrable_const _), integral_const, probReal_univ, one_smul,
      add_right_comm _ (if d = .minus then _ else _), sluice, add_sub_cancel_right]
    · exact h.allowed σ hf d j i
    · have hf' := h.glow.continuous
      have hw := (h.puff.width h.tpos j).sound.continuous_read
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Finset.sum_add_distrib] -- also distributes drift + ε
    rw [manifest, mul_add, add_assoc]
    refine add_le_add le_rfl ?_
    simp_rw [wing_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have le := mul_le_mul_of_nonneg_left hf.small (σ.depth.shelf J).pos.le
    linear_combination 2 * le +
      2 * (Fintype.card J : ℝ) * (B * drift t + 4 * ε) * (pitch_mul k M)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths
