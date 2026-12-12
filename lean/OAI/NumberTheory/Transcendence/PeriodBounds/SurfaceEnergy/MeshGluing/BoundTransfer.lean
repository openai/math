module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.HolePlacement
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceMetrics
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.DiskAttenuation
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.RelaxedBounds

/-!
# Transferring a tracking bound

Mimic a system of thin holes P by a system with rounder holes Q
(same centers). Assume tracking is already known for the latter;
the issue then is to control the variation inside Q, for a solution
on P. We do this via slit attenuation on a collar of Q.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
open scoped unitInterval

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]

-- Generalizes former 'fullDisk' from HemProof (keep full lens for
-- collar, cf Dew's small bud).
public theorem fullCollar {A h : ℝ} (room : FieldRecovery.Round S A h)
    (x : S) {b : ℝ} (pb : 0 ≤ b) :
    ∃ P : Port S, P.center = x ∧ (P.add b).sound ∧ (P.add b).disk ⊆ closedBall x (A*h) ∧
      closedBall x (Real.exp (-b) ^ A * h / A) ⊆ P.disk := by
  obtain ⟨t, r, rfl, l⟩ := room x
  let Q : Port S := ⟨t, Real.log r⟩
  have e : Q.radius = r := Real.exp_log l.scale
  refine ⟨Q.add (-b), rfl, ?_⟩
  rw [Port.add_add, neg_add_cancel, Port.add_zero]
  unfold Port.disk Port.sound
  rw [Port.radius_add, e, mul_comm r]
  refine ⟨l.source, ?_, l.inner _ (Real.exp_pos _) (by simpa)⟩
  simpa using l.outer 1 one_pos le_rfl

-- Use Mathlib continuous induction (cf Arcs/Surface/Development/Metric).
private theorem slit {P R : Port S} (hp : P.sound) (hr : R.sound)
    (eq : R.center = P.center)
    (far : ¬ P.disk ⊆ R.disk) :
    ∃ γ : C(I, ℂ), R.radius ≤ ‖γ 0‖ ∧ γ 1 = 0 ∧ ∀ t, R.tile (γ t) ∈ P.disk := by
  have pc : IsPathConnected P.disk :=
    ((convex_closedBall ..).isPathConnected ⟨_, mem_closedBall_self P.radius_pos.le⟩).image'
      (P.tile.continuousOn.mono hp)
  by_contra no
  refine far fun x hx => ?_
  obtain ⟨f, path⟩ := pc.joinedIn R.center (eq ▸ P.center_mem_disk) x hx
  suffices Icc 0 1 ⊆ f ⁻¹' R.disk by simpa using this (right_mem_Icc.mpr zero_le_one)
  refine ((hr.closed.preimage f.continuous).inter isClosed_Icc
    ).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ?_ fun u _ span => ?_
  · simpa using R.center_mem_disk
  suffices h : f u ∈ R.core from
    f.continuous.continuousWithinAt
      (mem_of_superset (hr.core_open.mem_nhds h) R.core_subset_disk)
  by_contra h
  let g t := f (u * unitInterval.symm t)
  have m t : g t ∈ R.tile.target := hr.disk_target (span ⟨bot_le, unitInterval.mul_le_left⟩)
  refine no ⟨⟨_, R.tile.symm.continuousOn.comp_continuous (by unfold g; fun_prop) m⟩, ?_, ?_, ?_⟩
  · refine le_of_not_gt fun bad => h ⟨_, mem_ball_zero_iff.mpr bad,
      (R.tile.right_inv (m 0)).trans (by simp [g])⟩
  · change R.tile.symm (g 1) = 0
    simpa [g] using (show R.tile.symm R.center = 0 from R.tile.left_inv hr.zero)
  · intro t; change R.tile (R.tile.symm (g t)) ∈ _
    rw [R.tile.right_inv (m t)]
    exact path _

private theorem shorten {P Q : Port S} {b : ℝ} (pb : 16 < Real.exp b)
    (hp : P.sound) (hq : (Q.add b).sound)
    (eq : Q.center = P.center)
    (far : ¬ P.disk ⊆ (Q.add b).disk)
    {u : S → ℝ} (sh : SH u (Q.add b).disk)
    (nn : ∀ x, 0 ≤ u x) {M : ℝ} (hi : ∀ x ∈ (Q.add b).disk, u x ≤ M)
    (zero : ∀ x ∈ P.disk, u x = 0) :
    ∀ x ∈ Q.disk, u x ≤ 7/8 * M := by
  obtain ⟨γ, start, finish, path⟩ := slit hp hq eq far
  have p := Q.radius_pos
  have r : 16 * Q.radius < (Q.add b).radius := by
    rw [Q.radius_add, mul_comm]
    exact mul_lt_mul_of_pos_left pb p
  have sub := closedBall_subset_closedBall (x := (0:ℂ)) r.le
  rintro _ ⟨z, hz, rfl⟩
  exact DiskAttenuation.gain (by positivity)
    ((sh Q.tile).mono fun _ hz => ⟨hq (sub hz), _, sub hz, rfl⟩)
    (fun _ _ => nn _) (fun _ hz => hi _ ⟨_, sub hz, rfl⟩) γ
    (r.trans_le start) finish (fun t _ => zero _ (path t)) z (by simpa using hz)

variable {ι : Type}

private theorem compare [Finite ι] [IsSurface S] [CompactSpace S]
    {P Q : ι → Port S}
    (hp : Legal P) (hq : Legal Q)
    (ld : Loaded Q) {b : ℝ} (pb : 16 < Real.exp b)
    (big : ∀ i, ((Q i).add b).sound)
    (eq : ∀ i, (Q i).center = (P i).center)
    (far : ∀ i, ¬ (P i).disk ⊆ ((Q i).add b).disk)
    (separate : ∀ i x, x ∈ ((Q i).add b).disk → x ∈ (P i).disk ∨ x ∈ ocean P)
    {X : Type*} [MetricSpace X] [WSpace X] {a : ι → X} {u v : S → X}
    (hu : Filled P a u) (hv : Filled Q a v)
    {L : ℝ} (nn : 0 ≤ L)
    (flat : ∀ i x, x ∈ (P i).disk ∨ x ∈ ((Q i).add b).disk → dist (v x) (a i) ≤ L)
    (x) :
    dist (u x) (v x) ≤ 7 * L := by
  let f x := dist (u x) (v x)
  have cf : Continuous f := hu.continuous.dist hv.continuous
  obtain ⟨y, -, top⟩ := isCompact_univ.exists_isMaxOn ⟨x, trivial⟩ cf.continuousOn
  have step i z (hz : z ∈ (Q i).disk) : f z ≤ 7/8 * (f y + L) := by
    rw [show f z = dist (u z) (a i) by unfold f; rw [hv.eq i hz]]
    have zero z (hz : z ∈ (P i).disk) : dist (u z) (a i) = 0 :=
      dist_eq_zero.mpr (hu.eq i hz)
    refine shorten pb (hp.sound i) (big i) (eq i) (far i) ?_
      (fun _ => dist_nonneg) ?_ zero z hz
    · -- As in FieldRecovery.Chapelet 'renew' and FieldRecovery.Mist.
      refine SH.of_support (hu.continuous.dist continuous_const).continuousOn fun t ht => ?_
      rcases separate i t (interior_subset ht) with h|h
      · exact ⟨_, univ_mem, _, SH.const 0, (zero t h).le, fun _ _ => dist_nonneg⟩
      · exact ⟨_, hp.isOpen_ocean.mem_nhds h, _, hu.weakHarmonic.sh_dist (WeakHarmonic.const _),
          le_rfl, fun _ _ => le_rfl⟩
    · exact fun z hz => (dist_triangle ..).trans (add_le_add (top (mem_univ z))
        (flat i z (.inr hz)))
  have sh : SH f (ocean P ∩ ocean Q) :=
    (hu.weakHarmonic.mono inter_subset_left).sh_dist (hv.weakHarmonic.mono inter_subset_right)
  suffices f y ≤ max L (7/8 * (f y + L)) by
    refine (top (mem_univ x)).trans ?_
    rcases le_max_iff.mp this with h|h <;> linarith only [nn, h]
  refine sh.le_open (hp.isOpen_ocean.inter hq.isOpen_ocean) cf y ?_ ?_
  · intro z _ hz
    rw [mem_inter_iff, mem_ocean, mem_ocean] at hz
    rcases not_and_or.mp hz with h|h
    · obtain ⟨i, hi⟩ := not_forall_not.mp h
      rw [show f z = dist (v z) (a i) by unfold f; rw [hu.eq i hi, dist_comm]]
      exact le_max_of_le_left (flat i z (.inl hi))
    obtain ⟨i, hi⟩ := not_forall_not.mp h
    exact le_max_of_le_right (step i z hi)
  · obtain ⟨i, hi⟩ := ld y
    exact ⟨_, hi, le_max_of_le_right (step i _ (Q i).center_mem_disk)⟩

universe u

public theorem mend [IsSurface S] [Finite ι]
    {M : Mesh ι} {p : ι → ℂ → S} (hp : M.Presents p) (m : dist = tread p 1)
    {r : ι → ℂ → ℂ} {P : ι → Port S} {w : ℝ}
    (hw : 0 ≤ w) (hs : ∀ i, Sits w (r i) (p i) (P i))
    {ρ A h : ℝ} (small : A*h < min ρ 1) (room : FieldRecovery.Round S A h)
    (size : ∀ i, closedBall (r i 0) ρ ⊆ interior patch ∧
      ∃ z ∈ r i '' closedBall 0 1, ρ ≤ dist z (r i 0))
    {b : ℝ} (pb : 0 < b) (eb : 16 < Real.exp b)
    {δ : ℝ} (pd : 0 < δ) (hd : δ < min (Real.exp (-b) ^ A * h / A) 1)
    {D : ℝ} (pD : 0 < D)
    (fake : ∀ Q s, (∀ i, Sits b (s i) (p i) (Q i)) →
      (∀ i, InnerRadiusBound δ (s i)) → Here.{u} M p s Q D) :
    Here.{u} M p r P (7 * (D + 2) + D) := by
  have := hp.compact
  rw [lt_min_iff] at hd small
  choose Q eq snd sub big using fun i => fullCollar room (P i).center pb.le
  have margin i := (closedBall_subset_closedBall small.1.le).trans (size i).1
  have near i : ((Q i).add b).disk ⊆ p i '' closedBall (r i 0) (A*h) := by
    intro x hx
    refine hp.lift_closedBall one_pos (margin i) small.2 ?_
    rw [← m, ← (hs i).center]
    exact mem_closedBall'.mp (sub i hx)
  have far i : ¬ (P i).disk ⊆ ((Q i).add b).disk := by
    intro inside
    rw [(hs i).disk hw] at inside
    obtain ⟨z, hz, d⟩ := (size i).2
    obtain ⟨y, hy, e⟩ := near i (inside ⟨_, hz, rfl⟩)
    obtain rfl := hp.injOn i (margin i hy) ((hs i).inner_subset hw hz) e
    exact small.1.not_ge (d.trans hy)
  choose s sit using fun i => sits_of_here (snd i) ((near i).trans (image_mono (margin i)))
  have center i : r i 0 = s i 0 := (hp.eq_of_mem_interior
    ((hs i).into (by simpa using (Real.exp_pos w).le)) (sit i).zero
    (by rw [← (hs i).center, ← (sit i).center, eq])).2
  have pud i : InnerRadiusBound δ (s i) := by
    rw [(sit i).pudgy_tread_iff hp pb.le pd.le hd.2, ← m, eq]
    exact fun _ hx => big i (mem_closedBall'.mpr (le_trans hx hd.1.le))
  have within i : (P i).disk ⊆ p i '' interior patch := by
    simpa using ((hs i).restrict hw).here
  intro X _ _ _ _ _ _ _ f L lip fit u hu i z hz
  have rigQ := rig hp pb sit
  obtain ⟨v, hv⟩ := (PureSpace.rates rigQ.legal).solve (fun i => f i (r i 0))
  have tv := fake Q s sit pud lip fit (u := v) (by simp_rw [← center]; exact hv)
  rw [add_mul, mul_assoc]
  refine (dist_triangle _ (v (p i z)) _).trans (add_le_add ?_ (tv i z hz))
  refine compare ((legal_puff hp hs).puff_base hw) rigQ.legal rigQ.loaded
    eb snd eq far ?_ hu hv (by positivity) ?_ _
  · intro j x hx
    obtain ⟨y, hy, rfl⟩ := (sit j).here hx
    refine or_iff_not_imp_left.mpr fun h => mem_ocean.mpr fun k hk => ?_
    obtain ⟨u, hu', e⟩ := within k hk
    obtain rfl := (hp.eq_of_mem_interior hu' (interior_subset hy) e).1
    exact h hk
  · intro j x hx
    obtain ⟨y, hy, rfl⟩ := hx.elim (fun h => within j h) (fun h => (sit j).here h)
    have ym := interior_subset hy
    rw [add_mul, mul_comm 2]
    refine (dist_triangle ..).trans (add_le_add (tv j y ym)
      (((lip j).dist_le_mul _ ym _ (hs j).zero).trans
        (mul_le_mul_of_nonneg_left (dist_le_two ym (hs j).zero) L.coe_nonneg)))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
