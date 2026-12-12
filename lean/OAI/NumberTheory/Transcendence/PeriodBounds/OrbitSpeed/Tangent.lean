module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MetricEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.ShrinkingPatches
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.Lamination
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FixedTarget
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceStability
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceDensity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PullbackTensor

/-!
# Tangent argument for local orbit theorem

Go to a tangent limit of dilations around the center of the orbit chart.
The chart gives a flat with translation property (`Scans` section of the argument;
`Scans.shift` lifts the movements).
Thus by the lamination trick the limit primitive has the desired dial on linear maps.
At typical points of any test map,
its dilations give such a linear limit with matching energy.
Thus strong stability reads the primitive on them,
so by differentiation of integrals again we read the original primitive:
see `strong`, `reflected`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter MeasureTheory SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology NNReal
open UL MetricMesh

universe u v

/-- Metric version of Late.lift: adapted from
OAI.NumberTheory.Transcendence.Schanuel.D.Ancient.Mount
(where also W-preservation; there specialized to circuit Late limits). -/
theorem liftIso
    {ι : Type*} {X : ι → Type*} {Y : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
    {U : Ultrafilter ι} {o : ∀ i, X i} {o' : ∀ i, Y i} {f : ∀ i, X i → Y i}
    (hi : ∀ n, Isometry (f n))
    (h : Near U (fun n => f n (o n)) o') :
    ∃ g : UL U o → UL U o', Isometry g ∧
      ∀ ⦃x a⦄, Lim x a → Lim (fun n => f n (x n)) (g a) := by
  have hex (a : UL U o) : ∃ b : UL U o', Lim (fun n => f n (a.rep n)) b := by
    apply Near.lim
    apply Near.trans _ h
    obtain ⟨C, hC⟩ := a.lim_rep.bounded
    exact ⟨C, hC.mono fun n hn => ((hi n).dist_eq _ _).le.trans hn⟩
  choose g hg using hex
  have hi' : Isometry g :=
    Isometry.of_dist_eq fun a b =>
      tendsto_nhds_unique ((hg a).dist (hg b))
        ((a.lim_rep.dist b.lim_rep).congr fun n => ((hi n).dist_eq _ _).symm)
  exact ⟨g, hi', fun x a hxa => (hg a).congr_dist <|
    ((a.lim_rep.eq_iff hxa).mp rfl).congr fun n => ((hi n).dist_eq _ _).symm⟩

namespace Focus

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type v} [MetricSpace X]
  {B : Form X} {a : E} {f : E → X}
  {p : E →L[ℝ] E →L[ℝ] ℝ}

def ray (f : E → X) (a v : E) (n) : At X n :=
  Zoom.mk (f (a + r n • v))

abbrev U := hyperfilter ℕ

abbrev RayUltralimit (f : E → X) (a : E) := UL U (ray f a 0)

/-- Tangent limit. -/
def Scans (F : E → RayUltralimit f a) : Prop := ∀ v, Lim (ray f a v) (F v)

lemma rayDist (md : HasQAt f (fun v => p v v) a) (v w : E) :
    Tendsto (fun n => dist (ray f a v n) (ray f a w n)) U
      (𝓝 (Real.sqrt (p (v - w) (v - w)))) :=
  ((md.2.tendsto tends tendsto_const_nhds tendsto_const_nhds).mono_left
    Nat.hyperfilter_le_atTop).congr fun _ => div_eq_inv_mul ..

lemma scans (md : HasQAt f (fun v => p v v) a) : ∃ F : E → RayUltralimit f a, Scans F :=
  ⟨fun v => (Near.of_tendsto (rayDist md v 0)).pt, fun _ => Near.lim_pt _⟩

variable {F : E → RayUltralimit f a}

lemma Scans.sq (h : Scans F) (md : HasQAt f (fun v => p v v) a) (v w : E) :
    dist (F v) (F w) ^ 2 = p (v - w) (v - w) := by
  rw [tendsto_nhds_unique ((h v).dist (h w)) (rayDist md v w)]
  exact Real.sq_sqrt (md.1 _)

lemma rayNear (a v : E) : Tendsto (fun n => a + r n • v) U (𝓝 a) := by
  simpa using (tendsto_const_nhds (x := a)).add
    (((tends.mono_left Nat.hyperfilter_le_atTop).mono_right nhdsWithin_le_nhds).smul_const v)

lemma Scans.lip (h : Scans F) (W : Wheel B a f) : ∃ K, LipschitzWith K F := by
  obtain ⟨K, s, hs, lip⟩ := W.lip
  refine ⟨K, LipschitzWith.of_dist_le_mul fun v w => le_of_tendsto ((h v).dist (h w)) ?_⟩
  filter_upwards [(rayNear a v).eventually (eventually_mem_set.mpr hs),
      (rayNear a w).eventually (eventually_mem_set.mpr hs)] with n hv hw
  refine (inv_mul_le_iff₀ (pos n)).mpr ((lip.dist_le_mul _ hv _ hw).trans ?_)
  rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg (pos n).le, mul_left_comm]

lemma Scans.compose (h : Scans F) (md : HasQAt f (fun v => p v v) a)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : V → E} {L : V →L[ℝ] E} {z : V} (hc : HasFDerivAt c L z) (hcz : c z = a) (v : V) :
    Lim (fun n => Zoom.mk (f (c (z + r n • v)))) (F (L v)) := by
  have straight : Tendsto (fun n => (r n)⁻¹ • (a + r n • L v - a)) atTop (𝓝 (L v)) :=
    HasMDAt.slope (hasFDerivAt_id a) tends tendsto_const_nhds
  have curved := HasMDAt.slope hc tends (tendsto_const_nhds (x := v))
  rw [hcz] at curved
  have close := md.2.tendsto_of tends straight curved
  simp only [sub_self, map_zero, Real.sqrt_zero] at close
  exact (h (L v)).congr_dist ((close.mono_left Nat.hyperfilter_le_atTop).congr
    fun _ => div_eq_inv_mul ..)

lemma Scans.sample (h : Scans F) (md : HasQAt f (fun v => p v v) a)
    {g : ℂ → X} {z : ℂ} {L} (P : Probe B a f g z L) (w : ℂ) :
    Lim (fun n => sample z g P.i n w) (F (L w)) :=
  (h.compose md P.diff.hasFDerivAt P.here w).congr
    (((rayNear z w).eventually P.matchAt).mono fun _ eq => congrArg Zoom.mk eq.symm)

variable {C : Form (RayUltralimit f a)} [Space X]

lemma Scans.shift [WSpace X]
    (h : Scans F) (md : HasQAt f (fun v => p v v) a)
    (W : Wheel B a f)
    (hm : ∀ n, MeshCosts.Melts B Zoom.val (r n)⁻¹ (form B n))
    (burn : MeshCosts.LimitBounds (form B) C) (v : E) :
    ∃ i, Isometry i ∧ C.MapsTo C i ∧ ∀ w, F (v + w) = i (F w) := by
  classical
  let good (x) := Isometry (W.move x) ∧ B.MapsTo B (W.move x)
  let x (n) := if good (a + r n • v) then a + r n • v else a
  have gx n : good (x n) := by
    unfold x; split
    · assumption
    · exact W.iso.self_of_nhds
  have hi (n) := act_iso (gx n).1 n
  have lim (w) : Lim (fun n => act (W.move (x n)) n (ray f a w n)) (F (v + w)) := by
    rw [← W.gradient]
    refine (h.compose md (W.smooth.differentiableAt one_ne_zero).hasFDerivAt
      W.unit.self_of_nhds.1 (v, w)).congr ?_
    filter_upwards [(rayNear a v).eventually W.iso, (rayNear (a, a) (v, w)).eventually W.acts]
      with n gn acts
    rw [acts, show x n = _ from ite_eq_left (show good _ from gn)]
    rfl
  obtain ⟨i, hi', e⟩ := liftIso hi (lim 0).bounded
  exact ⟨i, hi', burn.preserves hi
      (fun n => (hm n).keeps (hi n) (gx n).2 fun _ => rfl) @e,
    fun w => (lim w).unique (e (h w))⟩

variable (R : Belt C E)

lemma strong
    (md : HasQAt f (fun v => R.p v v) a)
    {g : ℂ → X} {z : ℂ} {L} (P : Probe B a f g z L) :
    energy 1 (R.f ∘ L) patch = volume.real patch * dirichlet 1 g z := by
  rw [← smul_eq_mul, ← setIntegral_const]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [R.dir_ae L] with w h
  rw [h]
  simp [dirichlet, dens, Op.inverse_one, Op.det_one, P.quad md]

omit [Space X] in
lemma reflection_value (L : ℂ →L[ℝ] E) :
    C.total (R.f ∘ L) patch = volume.real patch * R.b (L 1) (L Complex.I) := by
  rw [← smul_eq_mul, ← setIntegral_const]
  exact integral_congr_ae (ae_restrict_of_ae (R.b_ae L))

/-- Recover the density on all tests. -/
lemma reflected
    (md : HasQAt f (fun v => R.p v v) a)
    (h : Scans R.f)
    (ref : MeshCosts.WeakStability (form B) C)
    (hB : B.Local)
    {s : Set ℂ} {g : ℂ → X} (hs : IsOpen s) (hg : LocallyLipschitzOn s g) :
    ∀ᵐ z ∂volume.restrict s, ∀ L, Probe B a f g z L →
      B.beta g z = R.b (L 1) (L Complex.I) := by
  filter_upwards [ae_restrict_mem hs.measurableSet, diffs hs hg hB] with z hz hdiff L P
  obtain ⟨e, b⟩ := hdiff _ P.iso P.moves
  rw [← strong R md P] at e
  obtain ⟨K, lip⟩ := sample_lip hs hg hz P.iso
  have lim := ref.total (f := R.f ∘ L) ⟨⟨K, Nat.hyperfilter_le_atTop lip⟩,
    fun z _ => h.sample md P z⟩ MeshCosts.good_one (e.mono_left Nat.hyperfilter_le_atTop)
  rw [reflection_value] at lim
  exact mul_left_cancel₀ volumeReal_patch_pos.ne'
    (tendsto_nhds_unique (b.mono_left Nat.hyperfilter_le_atTop) lim)

lemma readout
    (D : Dial E) (dp : D.p = R.p) (db : ∀ x y, D.b x y = R.b x y)
    (md : HasQAt f (fun v => R.p v v) a)
    {g : ℂ → X} {z : ℂ} {L} (P : Probe B a f g z L)
    (b : B.beta g z = R.b (L 1) (L Complex.I)) :
    D.At B g z L := by
  constructor
  · rw [b, db]
  · simp [Form.cost, dirichlet, dens, Op.inverse_one, Op.det_one, P.quad md, b,
      Dial.bill, dp, db]
  · intro G h
    dsimp only
    have e := R.natural L ((G z).inverse) (by rw [Op.det_inverse]; positivity)
    rw [Op.det_inverse, ← div_eq_mul_inv, eq_div_iff h.ne'] at e
    refine ⟨by rw [db, e, b], ?_⟩
    rw [dirichlet, dens, abs_of_pos h, P.quad md, P.quad md, b,
      Dial.bill, add_mul, dp, db, e]

variable [FiniteDimensional ℝ E]
  [MeshCosts.CuspComparison.{v}] [MeshCosts.Scale.{v,v}]

lemma reads
    (md : HasQAt f (fun v => R.p v v) a)
    (h : Scans R.f)
    (ref : MeshCosts.WeakStability (form B) C)
    (test : Tested C)
    (hB : B.Local)
    (W : Wheel B a f) :
    ∃ D, Wheel.Reads B a f D := by
  obtain ⟨D, dp, db⟩ := R.dial test
  have md' : HasQAt f (fun v => D.p v v) a := by simpa only [dp]
  refine ⟨D, md', pace_sq md', ?_⟩
  intro s hs g L hg
  have probes (z) (hz : z ∈ s) : Nonempty (Probe B a f g z (L z)) := by
    obtain ⟨i, c, hi, m, hc, d, e⟩ := hg z hz
    exact ⟨i, c, hi, m, hc, d, e⟩
  have lip : LocallyLipschitzOn s g := by
    intro z hz
    rw [hs.nhdsWithin_eq hz]
    exact (probes z hz).some.lip W
  refine ⟨lip, ?_⟩
  filter_upwards [ae_restrict_mem hs.measurableSet, reflected R md h ref hB hs lip]
    with z hz b
  obtain ⟨P⟩ := probes z hz
  exact readout R D dp db md P (b _ P)

open MeshCosts in
omit [Scale.{v,v}] in
lemma tested [WSpace X] [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    [Still.{0,v}] (h : B.Valid) : Tested B := by
  have shine_eq g : shine B false (fun _ => 1) g = B.cost g := by
    funext z
    simp [shine, Form.cost]
  have eq {g K} (hg : LipschitzWith K g) :
      (∫ z in patch, B.cost g z) = B.faceJ false (fun _ => 1) g := by
    rw [← shine_eq]
    exact shine_face h.toLocal false good_one ⟨_,hg.lipschitzOnWith⟩
  constructor
  · intro K g hg
    rw [← shine_eq]
    exact shine_integrable h.toLocal false good_one ⟨_,hg.lipschitzOnWith⟩
  · intro g u K L hg hu lim r hr
    simp_rw [eq (hu _)]
    exact still_face h false good_one (.of_forall fun n => (hu n).lipschitzOnWith)
      lim (hr.trans_eq (eq hg))

/-- The tangent argument. -/
theorem tangent
    [WSpace X] [CompleteSpace X] [DiskSpace X] [PureSpace X]
    [Spring.{v,v}] [MeshCosts.DilationBounds.{v,v}] [SweepEstimates.{0,v}] [MeshCosts.Flame.{0,v}]
    [MeshCosts.Still.{0,v}] (hB : B.Valid) (W : Wheel B a f) :
    ∃ D, Wheel.Reads B a f D := by
  obtain ⟨p, hp, md⟩ := W.momentum
  obtain ⟨F, h⟩ := scans md
  have : Nonempty X := ⟨f a⟩
  have : ∀ n, PureSpace (At X n) := pure
  have agrees : Agrees U (ray f a 0) := agrees_free _ _
  obtain ⟨C, hC, burn, _⟩ := MeshCosts.Flame.light (fun n => (melt hB n).valid) agrees
  have : PureSpace (RayUltralimit f a) := (SweepEstimates.up ..).pure agrees
  let R : Belt C E :=
    ⟨hC.toLocal, p, hp, F, h.sq md, h.lip W, h.shift md W (melt hB) burn⟩
  exact reads R md h burn.smolders (tested hC) hB.toLocal W

end Focus

theorem Engine.of_prerequisites
    [Spring.{v,v}] [MeshCosts.DilationBounds.{v,v}] [SweepEstimates.{0,v}] [MeshCosts.Flame.{0,v}]
    [MeshCosts.CuspComparison.{v}] [MeshCosts.Scale.{v,v}] [MeshCosts.Still.{0,v}] : Engine.{u,v} where
  dial h _ _ W := Focus.tangent h W

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
