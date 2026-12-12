module

public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.ReturnTests
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Ultralimit

/-!
# Transport estimates from interpolation

The return estimates and tail bounds control displacement along each step of a path.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

open Presentation Circuit CAT Calibration Pairing Swap Leakage Holonomy PathTransport Filter Topology MovingFlags
open scoped PathTransport.Speed

variable {p : Plan} {f : SelectedScales p} {E : StateFamily f}
variable {P : Pole} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ → ℕ}

variable {χ : SiteReadout f E P d ι B} {L : Lamp (pathRack d ι B)}

abbrev horizon (f : SelectedScales p) : LogScale f.V := ⟨_,f.K_grows⟩

variable (f d B) in
abbrev hitIso (i : f.I) (j : ι) (a : Holonomy.Loop P) :
    (duoRack d ι B).post p (f.n i) ⇝ (duoRack d ι B).post p (f.n i) :=
  MatrixIso.perm (fun b => pairPerm d (B (f.n i)) (Calibration.Site b) j a)

variable (f d ι B) in
abbrev banks (i : f.I) := (duoRack d ι B).post p (f.n i)

variable (χ L)

/-- Compatibility of an observed joint state with the states attached to nodes.
Home: close at very close sites with the same limit.
Twist: transfer along varying deck transformations of a single endpoint. -/
structure TravelEstimate (s : p.P) (M : ℝ) (t : f.I → Holonomy.Site P ι)
    (z : ∀ i, StateLimit (E i s) (banks f d ι B i)) : Prop where
  diameter (x : Node f P ι) :
    ∀ᶠ i in f.V, dist (z i) (χ.join L x i s) ≤ M
  home (x : Node f P ι) (h : Tendsto t f.V (𝓝 x.ref)) (shy : RapidlyClose (horizon f) t x.site)
      {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (z i) (χ.join L x i s) ≤ ε
  twist (x : Node f P ι) (j : ι) (a : f.I → Holonomy.Loop P)
      {t' : f.I → Holonomy.Site P ι} (h : Tendsto t' f.V (𝓝 x.ref))
      (shy : RapidlyClose (horizon f) t' x.site)
      (mon : ∀ᶠ i in f.V, t i = (t' i).twist (hit j (a i)))
      {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (z i) (run (hitIso f d B i j (a i)) (χ.join L x i s)) ≤ ε

open Metric MeasureTheory

def Passage (s : p.P) (M : ℝ) : Prop :=
  ∀ (k : f.I → ℂ → Holonomy.Site P ι), BoundedDisks (horizon f) d k →
  ∃ z : ∀ i, ℂ → StateLimit (E i s) (banks f d ι B i),
    (∀ i, WHolo (z i) (closedBall 0 1)) ∧
    ∀ w : DiscPoints f.I, TravelEstimate χ L s M (fun i => k i (w i)) (fun i => z i (w i))

variable {χ L} {s : p.P} {M τ ω : ℝ}

lemma ReturnDisk.ReturnDiskBounds.failure {k : ReturnDisk P} {x y : Dot P} {w H}
    (h : k.ReturnDiskBounds H ω x y w) :
    circleMeasure.real k.goodᶜ ≤ ω := by
  have I : Integrable k.gap circleMeasure :=
    k.gap.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [show k.goodᶜ = {z | 1 ≤ k.gap z} from Set.ext (fun z => (not_lt (a := k.gap z) (b := 1)))]
  exact (one_mul _).symm.trans_le
    ((mul_meas_ge_le_integral_of_nonneg (.of_forall h.nonneg) I _).trans h.small.le)

lemma liftSuccess_disk {J : Type} {w : ThermalScale J} {e : ThermalSystem w} {V : ThermalReg w}
    {m : Mask V} {x y : StateLimit e V} {g : ℂ → StateLimit e V}
    (fail : circleMeasure.real m.goodᶜ ≤ ω)
    (hg : WHolo g (closedBall 0 1))
    (start : dist (g 0) y ≤ τ)
    (radius : ∀ z : Circle, dist (g z) x ≤ M)
    (visit : ∀ z ∈ m.good, dist (g z) (run (MatrixIso.perm (m.perm z)) x) ≤ τ) :
    m.LiftSuccess x y M τ ω := by
  let u : C(Circle, StateLimit e V) :=
    ⟨_, hg.continuousOn.comp_continuous continuous_subtype_val
      (fun z => sphere_subset_closedBall z.property)⟩
  have eq : wCenter u = g 0 :=
    hg.center _ ⟨continuousOn_id,differentiableOn_id⟩ (fun _ h => h) _ (fun _ => rfl)
  exact ⟨_, ⟨fail, u, eq.symm ▸ start, radius, visit⟩,
    fun _ _ => (UL.lim_rep x).run _⟩

lemma Passage.admits (π : Passage χ L s M)
    (x y : Node f P ι) (j : ι) (eq : ∀ᶠ i in f.V, Replace j (x.site i) (y.site i))
    (ω : ℝ) (hτ : 0 < τ) :
    Admits (W := fun i => p.sky (f.n i)) (band := fun i => B (f.n i)) (n := d)
      (horizon f) j x.site y.site ω
      (fun i m => m.LiftSuccess (χ.join L x i s) (χ.join L y i s) M τ ω) := by
  intro w nook k safe flies
  obtain ⟨z,hz,on⟩ := π _ safe
  have start : ∀ᶠ i in f.V, dist (z i 0) (χ.join L y i s) ≤ τ := by
    have eq' := flies.mono fun _ fly => fly.base
    obtain ⟨t,_,shy⟩ := nook_limit y.tendsto nook
    have t' := t.congr' (eq'.mono fun _ h => h.symm)
    refine (on 0).home y t' (fun C hp => ?_) hτ
    filter_upwards [shy C hp, eq'] with i bound e
    rw [← e] at bound
    exact bound
  have zr (a : Circle) : (a : ℂ) ∈ closedBall 0 1 := sphere_subset_closedBall a.2
  have radius : ∀ᶠ i in f.V, ∀ a : Circle, dist (z i a) (χ.join L x i s) ≤ M :=
    uniform fun a => (on fun i => ⟨_,zr (a i)⟩).diameter x
  have visit : ∀ᶠ i in f.V, ∀ a ∈ (k i).good,
      dist (z i a) (run (hitIso f d B i j
        (jump (x.site i (j,true)) ((k i).dot a))) (χ.join L x i s)) ≤ τ := by
    apply uniform_map
    intro a ha
    have ha' : ∀ᶠ i in f.V, NearEndpoint (j,true) (x.site i) (mist (horizon f) i) ((k i).z (a i)) := by
      filter_upwards [ha,flies,(mist_grows (horizon f)).eventually (eventually_ge_atTop 0)]
        with i good fly pos
      exact (fly.exit _ good).1.trans (Real.exp_le_exp.mpr (by linarith only [pos]))
    obtain ⟨t,_,shy⟩ := nook_limit x.tendsto ha'
    refine (on fun i => ⟨_,zr (a i)⟩).twist x j _ t shy ?_ hτ
    filter_upwards [flies,ha,eq] with i fly good e
    exact fly.hit (fun _ ne => (e _ ne).symm) good
  filter_upwards [flies,start,radius,visit] with i fly a b c
  refine liftSuccess_disk ?_ (hz i) a b ?_
  · rw [fly.mask_good]; exact fly.failure
  rw [fly.mask_good]; exact c

open Curves in
/-- The Leakage estimate anchored at cold; ports supply testing. -/
lemma cold_gate [CauchyBound] [ShearLaws] (diskCalibration : DiskCalibration)
    {J : Type} {w : ThermalScale J} {V : ThermalReg w} {e : ThermalSystem w} [e.Buffered]
    [TightFix e] [HasHol e] {pal : RowMaps e.cold} (laws : pal.Tailed tailNorm)
    {x y : StateLimit e V}
    {k : Type} [Field k] [Algebra k ℂ] {l : Curves.Line k} {F : Cover l} (hF : 0 < F.deg)
    {H η t T ζ : ℝ}
    {D : J → ℕ} [∀ i, NeZero (D i)]
    (tune : Tuned w D η H) (q : ErrorBudget η t T (M * 2) ζ τ ω)
    (short : tailNorm (StateLimit.cold e V) x t ≤ η/2)
    (deep : tailNorm (StateLimit.cold e V) x T ≤ ζ/2)
    {a b : ℂ} {u v u' v' : EndpointFamily F V}
    (port : Ports H a b u v
      (fun c m => m.LiftSuccess x (if c then y else x) M (τ/2) ω))
    (du : Drift H a u u') (dv : Drift H b v v') {xx yy}
    (hx : UL.Lim xx x) (hy : UL.Lim yy y) :
    ∀ᶠ n in hyperfilter ℕ,
      pal.leak (e.cold (mode w D) ⊠ xx n) (e.cold (mode w D) ⊠ yy n)
        (fun i => Meromorphic.exactTransport (u' i) (v' i) (D i)) ≤ 10^6 * η := by
  obtain ⟨menu,good,deck⟩ := diskCalibration.deck hF port
  obtain ⟨blue⟩ := deck D _ _ _ _ (bandOK_top ..) tune.1
    (tune.2.2.mono fun _ h => h.2) du dv
  rw [tailNorm_comm] at short deep
  have estimate := pal.eventually_estimate laws q short deep
    (by rw [mul_div_cancel_right₀ _ two_ne_zero]; exact good)
    (StateLimit.lim_pure e _) hx hy
  exact estimate.mono fun _ h => h blue tune (.cold _ _)

variable [HasMarkedCover] [CauchyBound] [ShearLaws] [∀ i s, (E i s).Buffered]
  [∀ i s, TightFix (E i s)] [∀ i s, HasHol (E i s)]

theorem Passage.travel (diskCalibration : DiskCalibration) (well : DiskReturn.PathReturns)
    {pal : ∀ i s, RowMaps (E i s).cold} (laws : ∀ i s, (pal i s).Tailed tailNorm)
    (π : Passage χ L s M) (hM : 0 < M)
    (tail : ∀ ε : ℝ, 0 < ε → ∃ R > 0, ∀ x : Node f P ι,
      ∀ᶠ i in f.V, tailNorm (StateLimit.cold _ _) (χ.join L x i s) R ≤ ε)
    {η : ℝ} (hη : 0 < η) {D : ℕ → ℕ → ℕ+}
    (hm : ∀ᶠ i in f.V, Modes p (f.n i) η (D (f.n i)))
    (x y : Node f P ι) (j : ι)
    (h : ∀ᶠ i in f.V, Replace j (x.site i) (y.site i)) :
    ∀ᶠ i in f.V, ∀ {u v},
      UL.Lim u (χ.join L x i s) → UL.Lim v (χ.join L y i s) →
      ∀ᶠ n in hyperfilter ℕ,
        let o := (E i s).cold ((modeRack D).post p (f.n i))
        (pal i s).leak (o ⊠ u n) (o ⊠ v n) (voyage d B D x y j i) ≤ 10^6 * η := by
  obtain ⟨t,ht,short⟩ := tail ((η / 2)/2) (by positivity)
  obtain ⟨ζ,hζ,mk⟩ := exists_errorBudget (half_pos hη) ht
  obtain ⟨T,hT,deep⟩ := tail (ζ / 2) (half_pos hζ)
  obtain ⟨τ,hτ,q⟩ := mk T hT (M * 2) (by positivity)
  have port := ports well (j := j)
    (test := fun i c (m : Mask (banks f d ι B i)) => m.LiftSuccess (χ.join L x i s)
      (if c then χ.join L y i s else χ.join L x i s) M (τ/2) τ)
    x.tendsto y.tendsto hτ
    (π.admits x x j (.of_forall fun _ _ _ => rfl) τ (half_pos hτ))
    (π.admits x y j h τ (half_pos hτ))
  filter_upwards [short x, deep x, hm, x.inner_dot (j,true), y.inner_dot (j,true), port]
    with i sh dp mode xlim ylim pt u v hu hv
  exact (cold_gate diskCalibration (laws i s) (cover_deg_pos ..) (mode.tuned hη) q sh dp pt
    (drift_pin _ _ _ _ _ xlim) (drift_pin _ _ _ _ _ ylim) hu hv).mono fun _ le =>
      le.trans (mul_le_mul_of_nonneg_left (half_le_self hη.le) (by positivity))

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
