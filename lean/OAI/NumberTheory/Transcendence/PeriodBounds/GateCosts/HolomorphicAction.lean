module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Stability
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SingularDrift
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Interpolation
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Jets
import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Isometries
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# Fare tickets and strong holomorphic action

See predecessors e.g. Disk.Gauge. Here we do local normalization
and the strong continuity criterion; also extension on generated
hulls and compatibility with limits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL
open Filter Topology
open scoped BigOperators

open Metric MeasureTheory

variable {ι : Type} {b : ChargeScale ι} {X Y : Safe b.arch}
  {S : Safe b.arch → Type*} [Wires S] [∀ X, MetricSpace (S X)]

section fare
variable {g h : Tube X}

omit [∀ X, MetricSpace (S X)] in
lemma BoundedSurj.run_mul (hg : BoundedSurj g) (hh : BoundedSurj h) (x : S X) :
    run (glide (g*h)) x = run (glide g) (run (glide h) x) := by
  rw [glide_mul hg hh, run_seq]

lemma totalCharge_nonneg (x : S X) (g : Tube X) : 0 ≤ fare x g := dist_nonneg

@[simp] lemma fare_one (x : S X) : fare x 1 = 0 := by rw [fare, glide_one, run_id, dist_self]

lemma fare_zero (x : S X) (g : Tube X) : fare x g = 0 ↔ run (glide g) x = x := dist_eq_zero

lemma turnstile [IsometricGates S] (hg : BoundedSurj g) (hh : BoundedSurj h) (x : S X) :
    fare x (g⁻¹*h) = dist (run (glide g) x) (run (glide h) x) := by
  rw [fare, hg.inv.run_mul hh, glide_inv hg, ← dist_run (glide g), run_inv', dist_comm]

variable [IsometricGates S]

lemma BoundedSurj.fare_inv (hg : BoundedSurj g) (x : S X) : fare x g⁻¹ = fare x g := by
  rw [fare, glide_inv hg, ← dist_run (glide g), run_inv', dist_comm, fare]

lemma BoundedSurj.fare_mul (hg : BoundedSurj g) (hh : BoundedSurj h) (x : S X) :
    fare x (g*h) ≤ fare x g + fare x h := by
  rw [fare, hg.run_mul hh, add_comm, fare, fare, ← dist_run (glide g) (run (glide h) x) x]
  exact dist_triangle ..

lemma BoundedSurj.fare_wire (hg : BoundedSurj g) (e : ∀ i, X i ≃ Y i) (x : S X) :
    fare (run (AdmissibleGate.perm e) x) (Tube.rewire e g) = fare x g := by
  rw [fare, glide_wire _ hg, run_seq, run_seq, dist_run]
  let w : X ⇝ Y := AdmissibleGate.perm e
  change dist (run (glide g) (run (invG w) _)) _ = _
  rw [run_inv, fare]

lemma fare_le (x y : S X) (g : Tube X) : fare x g ≤ fare y g + 2 * dist x y := by
  apply (dist_triangle4 _ (run (glide g) y) y _).trans
  rw [dist_run, dist_comm y, fare]
  linarith

end fare

section hull
variable {D : Type*} [MetricSpace D] [Space D] [WSpace D] {A B : Set D}

lemma mem_hull {x : D} :
    x ∈ hull A ↔ ∀ B, Keeps B → A ⊆ B → x ∈ B := by simp [hull]

lemma subset_hull : A ⊆ hull A := fun _ hx => mem_hull.mpr fun _ _ h => h hx

lemma Keeps.hull_subset (h : Keeps B) (ha : A ⊆ B) : hull A ⊆ B :=
  fun _ hx => mem_hull.mp hx _ h ha

lemma keeps_hull (A : Set D) : Keeps (hull A) where
  closed := isClosed_iInter fun _ => isClosed_iInter fun k => isClosed_iInter fun _ => k.closed
  convex _ hx _ hy t := mem_hull.mpr fun _ k h =>
    k.convex _ (k.hull_subset h hx) _ (k.hull_subset h hy) t
  stable _ hf := mem_hull.mpr fun _ k h =>
    k.stable _ (fun z => k.hull_subset h (hf z))

lemma Keeps.fill (h : Keeps A) {f : C(Circle, D)} (hf : ∀ z, f z ∈ A)
    {z : ℂ} (hz : z ∈ closedBall 0 1) : fill f z ∈ A :=
  (SurfaceEnergy.closed_iff_disk A).mp h.stable f hf hz

end hull

section
variable {D₁ D₂ : Type*} [MetricSpace D₁] [MetricSpace D₂]

open scoped unitInterval

lemma pairChords [Space D₁] [Space D₂]
    {f g : D₁ → D₂} (i : Isometry f) (j : Isometry g) (x y : D₁) (t : I) :
    dist (f (chord x y t)) (g (chord x y t)) ≤
      (1 - (t : ℝ))*dist (f x) (g x) + (t : ℝ)*dist (f y) (g y) := by
  rw [i.map_chord, j.map_chord]
  exact dist_chord_le ..

variable [WSpace D₁] [WSpace D₂]

lemma pairCenter {f g : D₁ → D₂} (i : WMap f) (j : WMap g) (x : C(Circle, D₁)) :
    dist (f (wCenter x)) (g (wCenter x)) ≤
      ∫ z, dist (f (x z)) (g (x z)) ∂OAI.Analysis.Harmonic.circleMeasure :=
  let h : Interpolation.OrbitDisk x (wCenter x) := ⟨x.continuous,rfl⟩
  (h.map i).dist_le (h.map j)

-- See also PeriodRelations Microstates.stable_dist; desired here in arbitrary universes.
lemma keepsPair [Space D₁] [Space D₂]
    {f g : D₁ → D₂} (i : Isometry f) (j : Isometry g)
    (p : WMap f) (q : WMap g) (r : ℝ) :
    Keeps {x | dist (f x) (g x) ≤ r} where
  closed := isClosed_le (p.continuous.dist q.continuous) continuous_const
  convex x hx y hy t :=
    (pairChords i j x y t).trans ((add_le_add
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left hy t.2.1)).trans_eq (by ring))
  stable x hx := (pairCenter p q x).trans ((integral_mono
    (loop_integrable ((p.continuous.dist q.continuous).comp x.continuous))
    (integrable_const r)
    hx).trans_eq (by simp))

end

section geom
variable [IsometricGates S] [Space (S X)]
open scoped unitInterval

lemma fare_chord (x y : S X) (g : Tube X) (t : I) :
    fare (chord x y t) g ≤ (1 - (t : ℝ)) * fare x g + (t : ℝ) * fare y g :=
  pairChords (isometry_run _) isometry_id x y t

omit [Space (S X)] in
lemma continuous_fare (g : Tube X) : Continuous (fare (S := S) · g) :=
  (continuous_run _).dist continuous_id

variable [∀ X, WSpace (S X)] [PreservesInterpolation S]

omit [IsometricGates S] [Space (S X)] in
private lemma wetSelf : WMap (id : S X → S X) :=
  (show (run idG : S X → S X) = id from funext (fun x => run_id x)) ▸ PreservesInterpolation.wMap_run _

omit [IsometricGates S] [Space (S X)] in
lemma fare_center (x : C(Circle, S X)) (g : Tube X) :
    fare (wCenter x) g ≤ ∫ z, fare (x z) g ∂OAI.Analysis.Harmonic.circleMeasure :=
  pairCenter (PreservesInterpolation.wMap_run _) wetSelf x

omit [Space (S X)] in
lemma fare_psh {f : ℂ → S X} {K : Set ℂ} (hf : WHolo f K) (g : Tube X) :
    OAI.Analysis.Harmonic.Subharmonic (fun z => fare (f z) g) K :=
  hf.psh (continuous_fare g) (fare_center · g)

lemma keeps_fare (g : Tube X) (r : ℝ) : Keeps {x : S X | fare x g ≤ r} :=
  keepsPair (isometry_run _) isometry_id (PreservesInterpolation.wMap_run _) wetSelf _

end geom

/-!
Probe test pulled to a criterion on a family acting through
any admissibility convention and implementation. Used also
for the strengthening from floating gates to active probes,
in VibratoProof.
-/

def Readily (ok : Tube X → Prop) (play : Tube X → (X ⇝ X))
    {P : Type*} [TopologicalSpace P] (g : P → Tube X)
    (K : Set P) (z : P) (A : Set (S X)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝[K] z, ∀ v, (∀ i, v i ∈ U) →
    ok (probe g v) ∧
    ∀ x ∈ A, dist (run (play (probe g v)) x) (run (play (g z)) x) ≤ ε

def Listens (S : Safe b.arch → Type*) [Wires S]
    (ok : Tube X → Prop) (play : Tube X → (X ⇝ X)) : Prop :=
  ∀ g h, ok g → ok h → (∀ᶠ i in b.U, g i = h i) →
    ∀ x : S X, run (play g) x = run (play h) x

section
variable {ok : Tube X → Prop} {play : Tube X → (X ⇝ X)}

lemma Readily.align (k : Listens S ok play) {P : Type*} [TopologicalSpace P] {g : P → Tube X}
    {K : Set P} {z : P} {A : Set (S X)}
    (h : Readily ok play g K z A) (hz : z ∈ K)
    {v : ι → P} (hv : Tendsto v b.U (𝓝[K] z)) (hf : ok (probe g v))
    {x} (hx : x ∈ A) :
    run (play (probe g v)) x = run (play (g z)) x := by
  classical
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨U,hU,h⟩ := h ε he
  let w i := if v i ∈ U then v i else z
  obtain ⟨hw,h⟩ := h w (fun i => by
    unfold w
    split
    · assumption
    · exact mem_of_mem_nhdsWithin hz hU)
  have e : run (play (probe g v)) x = run (play (probe g w)) x := by
    apply k _ _ hf hw
    have : ∀ᶠ i in b.U, w i = v i :=
      (hv.eventually hU).mono fun i hi => ite_eq_left hi
    exact this.mono fun i hi => by rw [probe, probe, hi]
  rw [zero_add, e]
  exact h x hx

variable {P : Type*} [TopologicalSpace P] {g : P → Tube X} {K : Set P} {z : P}
  {A B : Set (S X)}

lemma Readily.comp {P' : Type*} [TopologicalSpace P'] {K' : Set P'}
    {p : P' → P} {z : P'} (h : Readily ok play g K (p z) A) (hp : Tendsto p (𝓝[K'] z) (𝓝[K] (p z))) :
    Readily ok play (g ∘ p) K' z A := by
  intro ε he
  obtain ⟨_,hU,h⟩ := h ε he
  exact ⟨_, hp hU, fun v hv => h (p ∘ v) hv⟩

lemma Readily.cont (h : Readily ok play g K z A) {x} (hx : x ∈ A) :
    ContinuousWithinAt (fun w => run (play (g w)) x) K z := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨_,hu,h⟩ := h (ε/2) (by positivity)
  exact mem_of_superset hu fun w hw =>
    ((h (fun _ => w) (fun _ => hw)).2 x hx).trans_lt (half_lt_self he)

variable [IsometricGates S]

lemma Readily.limit (h : Readily ok play g K z A) {x} (hx : x ∈ A)
    {ι' : Type*} {l : Filter ι'} {v : ι' → P} {u : ι' → S X}
    (hv : Tendsto v l (𝓝[K] z)) (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun w => run (play (g (v w))) (u w)) l (𝓝 (run (play (g z)) x)) := by
  apply ((h.cont hx).tendsto.comp hv).congr_dist
  simp_rw [Function.comp_apply, dist_run]
  simpa using (tendsto_const_nhds (x := x)).dist hu

lemma Readily.hull [Space (S X)] [∀ X, WSpace (S X)] [PreservesInterpolation S]
    (h : Readily ok play g K z A) :
    Readily ok play g K z (hull A) := by
  intro ε he
  obtain ⟨_,hu,h⟩ := h ε he
  refine ⟨_,hu,fun v hv => ?_⟩
  obtain ⟨hf,h⟩ := h v hv
  refine ⟨hf,fun x hx => ?_⟩
  exact (keepsPair (isometry_run _) (isometry_run _) (PreservesInterpolation.wMap_run _) (PreservesInterpolation.wMap_run _) _)
    |>.hull_subset (fun y => h y) hx

end

lemma Strong.readily {P : Type*} [TopologicalSpace P] {g : P → Tube X} {K : Set P} {z : P}
    {A : Set (S X)} (h : Strong g K z A) :
    Readily BoundedSurj glide g K z A := h

section strong

variable {P : Type*} [TopologicalSpace P] {g : P → Tube X} {K : Set P} {z : P}
  {A B : Set (S X)}

lemma Strong.floats (h : Strong g K z A) (hz : z ∈ K) : BoundedSurj (g z) := by
  obtain ⟨_,hU,h⟩ := h 1 one_pos
  exact (h (fun _ => z) (fun _ => mem_of_mem_nhdsWithin hz hU)).1

lemma Strong.mono (h : Strong g K z A) (hb : B ⊆ A) : Strong g K z B := by
  intro ε he
  obtain ⟨_,hU,h⟩ := h ε he
  exact ⟨_,hU,fun v hv => ⟨(h v hv).1, fun _ hx => (h v hv).2 _ (hb hx)⟩⟩

lemma Strong.comp {P' : Type*} [TopologicalSpace P'] {K' : Set P'}
    {p : P' → P} {z : P'} (h : Strong g K (p z) A) (hp : Tendsto p (𝓝[K'] z) (𝓝[K] (p z))) :
    Strong (g ∘ p) K' z A :=
  h.readily.comp hp

lemma Strong.union (ha : Strong g K z A) (hb : Strong g K z B) :
    Strong g K z (A ∪ B) := by
  intro ε he
  obtain ⟨_,hu,h⟩ := ha ε he
  obtain ⟨_,hw,j⟩ := hb ε he
  refine ⟨_,inter_mem hu hw,fun v hv => ?_⟩
  obtain ⟨hf,h⟩ := h v fun i => (hv i).1
  exact ⟨hf, fun x hx => hx.elim (h x) ((j v fun i => (hv i).2).2 x)⟩

lemma Strong.cont (h : Strong g K z A) {x} (hx : x ∈ A) :
    ContinuousWithinAt (fun w => run (glide (g w)) x) K z :=
  h.readily.cont hx

variable [IsometricGates S]

lemma Strong.limit (h : Strong g K z A) {x} (hx : x ∈ A)
    {ι' : Type*} {l : Filter ι'} {v : ι' → P} {u : ι' → S X}
    (hv : Tendsto v l (𝓝[K] z)) (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun w => run (glide (g (v w))) (u w)) l (𝓝 (run (glide (g z)) x)) :=
  h.readily.limit hx hv hu

lemma Strong.hull [Space (S X)] [∀ X, WSpace (S X)] [PreservesInterpolation S]
    (h : Strong g K z A) (_hz : z ∈ K) : Strong g K z (hull A) :=
  h.readily.hull

end strong

section measured
variable [∀ X, WSpace (S X)] [Measured S]
open scoped Matrix.Norms.L2Operator

lemma run_congr {d e : X ⇝ X} (h : ∀ᶠ i in b.U, d.mat i = e.mat i)
    (x : S X) : run d x = run e x := by
  classical
  let f (z : ι → ℂ) : X ⇝ X := if z = 0 then d else e
  have t := Measured.major (fun i _ => e.mat i)
    (.of_forall fun _ => ⟨continuousOn_const, analyticOnNhd_const⟩)
    f (fun z _ => by by_cases k : z = 0; simpa [f,k]; simp [f,k])
    (ContinuousMap.const _ x) (ContinuousMap.const _ (run e x)) (ContinuousMap.const _ 0)
    (fun z _ _ => by
      have ni : Nonempty ι := (Eventually.of_forall (f := b.U) (fun _ => trivial)).exists.nonempty
      have ne : (fun i => (z i : ℂ)) ≠ 0 :=
        fun k => Circle.coe_ne_zero _ (congrFun k Classical.ofNonempty)
      simp [f,ne])
  simpa [f] using t

variable [Nice S]

lemma run_proportional {d e : X ⇝ X}
    (h : ∀ᶠ i in b.U, ∃ c : ℂ, d.mat i = c • e.mat i) (x : S X) :
    run d x = run e x := by
  have t : run (d ⨷ e) (x ⊠ x) = run (e ⨷ d) (x ⊠ x) := by
    apply run_congr
    filter_upwards [h] with i hi
    obtain ⟨c,eq⟩ := hi
    rw [eq]
    ext; simp [Matrix.kroneckerMap_apply]; ring
  rw [run_par, run_par] at t
  have a := sq_pack (run d x) (run e x) (run e x) (run d x)
  rw [t, dist_self] at a
  exact dist_eq_zero.mp (by nlinarith)

lemma with_phase (d : X ⇝ X) (p : ι → Circle) :
    ∃ e : X ⇝ X, ∀ i, e.mat i = (p i : ℂ) • d.mat i := by
  let g : Tube X := fun i => diag fun _ => (p i).toUnits
  have u : ∀ i, Uni (g i) := fun i => .diag fun _ => by simp
  refine ⟨d ⨟ glide g,fun i => ?_⟩
  rw [AdmissibleGate.mat_seq, (floats_uni u).mat, level_unitary (u i)]
  ext
  simp [g]

lemma det_analytic {Q : Type} [Fintype Q] [DecidableEq Q]
    {f : ℂ → Matrix Q Q ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun z => (f z).det) z :=
  MatrixAnalytic.AnalyticAt.matrix_det (MatrixAnalytic.analyticAt_matrix_iff.mpr
    (Leakage.analyticAt_l2.mp h))

open InnerProductSpace

lemma phase_normalizer {Q : Type} [Fintype Q] [DecidableEq Q]
    {g : ℂ → ComplexGL Q} {p : ℂ} {r : ℝ}
    (h : AnalyticOnNhd ℂ (fun z => (g z).val) (ball p r)) :
    ∃ k : ℂ → Circle, AnalyticOnNhd ℂ (fun z => (k z : ℂ) • level (g z)) (ball p r) := by
  have hh : HarmonicOnNhd (fun z => Real.log ‖(g z).val.det‖) (ball p r) :=
    fun z hz => (det_analytic (h z hz)).harmonicAt_log_norm (ComplexGL.det_ne _)
  obtain ⟨f,hf,hr⟩ := hh.exists_analyticOnNhd_ball_re_eq
  let u z := -(f z / (Fintype.card Q : ℝ))
  have hu : AnalyticOnNhd ℂ u (ball p r) := hf.div_const.neg
  use fun z => Circle.exp (u z).im
  apply (hu.cexp.smul h).congr isOpen_ball
  intro z hz
  have eq : (u z).re = -drone (g z) := by simp [u, hr hz, drone]
  change Complex.exp (u z) • (g z).val = (Circle.exp (u z).im : ℂ) • level _
  rw [level, smul_smul, Circle.coe_exp, ← eq, Complex.ofReal_exp,
    ← Complex.exp_add, add_comm, Complex.re_add_im]

local notation "D" => closedBall (0 : ℂ) 1
local notation "O" => ball (0 : ℂ) 1

lemma circle_closed (z : Circle) : (z : ℂ) ∈ D := by simp

lemma phase_major (g : ℂ → Tube X)
    (ha : ∀ᶠ i in b.U, ∃ k : ℂ → Circle,
      let f := (fun z => ((k z : Circle) : ℂ) • level (g z i))
      ContinuousOn f D ∧ AnalyticOnNhd ℂ f O)
    (hg : ∀ z, (∀ i, z i ∈ D) → BoundedSurj (probe g z))
    (x y : C(Circle, S X)) (c : C(Circle, ℝ))
    (h : ∀ (z : ι → Circle) (p : Circle), Tendsto z b.U (𝓝 p) →
      dist (run (glide (probe g (fun i => z i))) (x p)) (y p) ≤ c p) :
    dist (run (glide (g 0)) (wCenter x)) (wCenter y) ≤ ∫ z, c z ∂OAI.Analysis.Harmonic.circleMeasure := by
  obtain ⟨k,hk⟩ := ha.choice
  choose e he using fun z => with_phase (glide (probe g z)) (fun i => k i (z i))
  have ha (z) (p : S X) : run (e z) p = run (glide (probe g z)) p :=
    run_proportional (.of_forall fun i => ⟨_,he z i⟩) p
  change dist (run (glide (probe g 0)) _) _ ≤ _
  rw [← ha]
  refine Measured.major (fun i z => (k i z : ℂ) • level (g z i)) hk e ?_ x y c ?_
  · intro z hz
    have j := hg z (by
      intro i
      rcases hz with rfl|hz
      · simp
      · simp [hz i])
    exact .of_forall fun i => by rw [he, j.mat]; rfl
  · intro z p hp
    rw [ha]; exact h z p hp

omit [Nice S] in
private lemma listens_glide : Listens S (BoundedSurj (X := X)) glide :=
  fun _ _ hg hh e x =>
    run_congr (e.mono fun i h => by rw [hg.mat,hh.mat,h]) x

omit [Nice S] in
lemma Strong.align {P : Type*} [TopologicalSpace P] {g : P → Tube X}
    {K : Set P} {z : P} {A : Set (S X)}
    (h : Strong g K z A) (hz : z ∈ K)
    {v : ι → P} (hv : Tendsto v b.U (𝓝[K] z)) (hf : BoundedSurj (probe g v))
    {x} (hx : x ∈ A) :
    run (glide (probe g v)) x = run (glide (g z)) x :=
  h.readily.align listens_glide hz hv hf hx

variable [IsometricGates S]

omit [Nice S] [Measured S] in
lemma wholo_from_probe {ok : Tube X → Prop} {play : Tube X → (X ⇝ X)}
    (listen : Listens S ok play)
    (principle : ∀ g : ℂ → Tube X,
      (∀ᶠ i in b.U, ∃ k : ℂ → Circle, AnalyticOnNhd ℂ
        (fun z => (k z : ℂ) • level (g z i)) D) →
      (∀ z, (∀ i, z i ∈ D) → ok (probe g z)) →
      ∀ x y : C(Circle, S X),
      (∀ (z : ι → Circle) (p : Circle), Tendsto z b.U (𝓝 p) →
        run (play (probe g (fun i => z i))) (x p) = y p) →
      run (play (g 0)) (wCenter x) = wCenter y)
    [DiskSpace (S X)] {K : Set ℂ} {u : ℂ → S X}
    (hu : WHolo u K) {g : ℂ → Tube X}
    (ha : ∀ z ∈ interior K, ∃ V ∈ 𝓝 z, ∀ᶠ i in b.U,
      AnalyticOnNhd ℂ (fun w => (g w i).val) V)
    (h : ∀ z ∈ K, Readily ok play g K z {u z}) :
    WHolo (fun z => run (play (g z)) (u z)) K := by
  have hc : ContinuousOn (fun z => run (play (g z)) (u z)) K :=
    fun z hz => (h z hz).limit rfl tendsto_id (hu.continuousOn z hz)
  apply WHolo.of_locally hc
  intro z hz
  obtain ⟨V,hV,ha⟩ := ha z hz
  obtain ⟨U,hU,hf⟩ := h z (interior_subset hz) 1 one_pos
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hz)] at hU
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem hU hV) (mem_interior_iff_mem_nhds.mp hz))
  have hs' : ball z r ⊆ K := fun _ hw => (hs hw).2
  refine ⟨_, ball_mem_nhds z hr, WHolo.of_interior (hc.mono hs') ?_⟩
  intro φ hφ hin y hy
  have hm := hin.mono_right interior_subset
  have mk : Set.MapsTo φ D K := hm.mono_right hs'
  let x : C(Circle, S X) := ⟨_, (hu.continuousOn.comp hφ.continuousOn mk).comp_continuous
    continuous_subtype_val circle_closed⟩
  rw [← hu.center φ ⟨hφ.continuousOn,hφ.differentiableOn.mono ball_subset_closedBall⟩ mk x (fun _ => rfl)]
  symm
  have ff (v : ι → ℂ) (hv : ∀ i, v i ∈ D) : ok (probe (g ∘ φ) v) :=
    (hf (φ ∘ v) fun i => (hs (hm (hv i))).1.1).1
  refine principle (g ∘ φ) ?_ ff x y ?_
  · filter_upwards [ha] with i hi
    obtain ⟨k,hk⟩ := phase_normalizer
      (hi.mono (show ball z r ⊆ V from fun _ ht => (hs ht).1.2))
    exact ⟨k ∘ φ, hk.comp hφ hm⟩
  · intro v p hp
    rw [hy]
    have vt : Tendsto (fun i => φ (v i)) b.U (𝓝[K] (φ p)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(hφ.continuousOn.comp_continuous continuous_subtype_val circle_closed).continuousAt.tendsto.comp hp,
          .of_forall fun i => mk (circle_closed _)⟩
    exact (h _ (mk (circle_closed p))).align listen (mk (circle_closed _)) vt
      (ff _ fun _ => circle_closed _) rfl

lemma wholo [DiskSpace (S X)] {K : Set ℂ} {u : ℂ → S X}
    (hu : WHolo u K) {g : ℂ → Tube X}
    (ha : ∀ z ∈ interior K, ∃ V ∈ 𝓝 z, ∀ᶠ i in b.U,
      AnalyticOnNhd ℂ (fun w => (g w i).val) V)
    (h : ∀ z ∈ K, Strong g K z {u z}) :
    WHolo (fun z => run (glide (g z)) (u z)) K :=
  wholo_from_probe listens_glide (by
    intro g ak ok x y e
    apply dist_le_zero.mp
    refine (phase_major g ?_ ok x y (ContinuousMap.const _ 0) ?_).trans_eq (by simp)
    · filter_upwards [ak] with i hi
      obtain ⟨k,hk⟩ := hi
      exact ⟨k,hk.continuousOn,hk.mono ball_subset_closedBall⟩
    · intro z p hp
      exact (dist_eq_zero.mpr (e z p hp)).le) hu ha h

lemma disk_action [DiskSpace (S X)] {A : Set (S X)} [Space (S X)] (hk : Keeps A)
    {g : ℂ → Tube X}
    (ha : ∀ᶠ i in b.U, AnalyticOnNhd ℂ (fun z => (g z i).val) O)
    (h : ∀ z ∈ D, Strong g D z A)
    (x y : C(Circle, S X)) (hx : ∀ z, x z ∈ A)
    (hy : ∀ z : Circle, y z = run (glide (g z)) (x z)) :
    wCenter y = run (glide (g 0)) (wCenter x) := by
  have w : WHolo (fun z => run (glide (g z)) (fill x z)) D := by
    apply wholo (wholo_fill x)
    · rw [interior_closedBall _ one_ne_zero]
      exact fun _ hz => ⟨_, isOpen_ball.mem_nhds hz,ha⟩
    · exact fun _ hz => (h _ hz).mono (Set.singleton_subset_iff.mpr (hk.fill hx hz))
  simpa using w.center id ⟨continuousOn_id, differentiableOn_id⟩ (Set.mapsTo_id _)
    y (by intro z; simp [hy])

end measured

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
