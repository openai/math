module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.Card
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Portage: windows of the covering of the punctured plane

Proof. Basic surface and covering space theory comes via SurfaceMetric
(notably Hull and Hoist), also Mathlib. Use Hull's lift of a tile
to lift the affine chart on a canonical disk. Shift compatibility
by uniqueness of lifts, then joint continuity by shift compatibility.
On a finite roof get legal ports; for cofinite base,
a meromorphic coordinate, with controlled orders off a fiber.

Credits as in Dock. Related lifts e.g. Curves.Taylor.SpectralProof,
PeriodBounds.SurfaceMetric.MetricDescent (same lift_tile idiom), PeriodBounds.SurfaceMetric.DiskLiftProof. Compare also the
latter's legality proof (Broadcast.lift) for general lifts of ports;
here, on the canonical windows, we use deck compatibility and
freeness to separate sheets.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open TopologicalSpace Set Metric Filter Topology SurfaceEnergy

variable {U : Opens ℂ} {a b : ℂ} {l : ℝ}

namespace Portage

/-- Also works for straits: no need of the bounding box here. -/
public lemma across {s : ℝ}
    (ha : ball a (Real.exp s) ⊆ (U : Set ℂ))
    (hb : ball b (Real.exp s) ⊆ (U : Set ℂ))
    (sep : Real.exp s ≤ dist a b)
    (hs : l ≤ s - 1) : Twins U a b l := by
  have h := Real.exp_lt_exp.mpr (show l < s by linarith)
  refine ⟨(closedBall_subset_ball h).trans ha, (closedBall_subset_ball h).trans hb, ?_⟩
  apply lt_of_lt_of_le _ sep
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right Real.exp_one_gt_two (Real.exp_pos _))
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

private lemma circ_ball (a : ℂ) (h : (U : Set ℂ)ᶜ.Nonempty) :
    circ U a = ball 0 (infDist a (U : Set ℂ)ᶜ) := by
  ext z
  rw [mem_ball, dist_zero_right]
  constructor
  · intro hz
    obtain ⟨w, hw, eq⟩ := U.isOpen.isClosed_compl.exists_infDist_eq_dist h a
    rw [eq, dist_comm]
    exact lt_of_not_ge fun he => hw (hz (mem_closedBall.mpr he))
  · exact fun hz => (closedBall_subset_ball hz).trans ball_infDist_compl_subset

private lemma circ_top (a : ℂ) (h : (U : Set ℂ) = univ) : circ U a = univ := by
  simp [circ, h]

private lemma circ_cv (U : Opens ℂ) (a : ℂ) : Convex ℝ (circ U a) := by
  by_cases h : (U : Set ℂ) = univ
  · rw [circ_top a h]
    exact convex_univ
  rw [circ_ball a (nonempty_compl.mpr h)]
  exact convex_ball _ _

private lemma circ_open (U : Opens ℂ) :
    IsOpen {q : ℂ × ℂ | q.2 ∈ circ U q.1} := by
  by_cases h : (U : Set ℂ) = univ
  · simp [circ_top _ h]
  simp only [circ_ball _ (nonempty_compl.mpr h), mem_ball, dist_zero_right]
  exact isOpen_lt continuous_snd.norm ((continuous_infDist_pt _).comp continuous_fst)

private lemma zero_circ (x : U) : 0 ∈ circ U x := by
  rw [circ, mem_ofPred, norm_zero, closedBall_zero, singleton_subset_iff]
  exact x.property

section Lift

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] {p : T → U}

private lemma window_of [Hull] (hp : Hol p) (hc : IsCoveringMap p) (x : T) :
    WindowOf p x (window p x) := by
  apply Classical.epsilon_spec
  have : Nonempty U := ⟨p x⟩
  let A := circ U (p x)
  have za : 0 ∈ A := zero_circ (p x)
  have oa : IsOpen A :=
    (circ_open U).preimage (continuous_const.prodMk continuous_id)
  let t := (openTile U).affine 1 (p x) one_ne_zero
  have zh {z : ℂ} (hz : z ∈ A) : (p x : ℂ) + z ∈ U :=
    hz (by simp [mem_closedBall])
  have sub : A ⊆ t.source := by
    intro z hz
    simpa only [t, Tile.affine_source, mem_preimage, openTile_source, one_mul, add_comm z]
      using! zh hz
  let c := t.sub A oa sub
  have ce {z : ℂ} (hz : z ∈ A) : (c z : ℂ) = (p x : ℂ) + z := by
    simp only [c, t, Tile.coe_sub, Tile.coe_affine, one_mul, add_comm z, openTile_apply _ (zh hz)]
  have ct : ContractibleSpace c.source :=
    (circ_cv U (p x)).contractibleSpace ⟨0, za⟩
  obtain ⟨d, hd, dc, eq⟩ := Hull.lift_tile hp c (fun y _ => hc y) inferInstance za
    (Subtype.ext <| by simp [ce za] : p x = c 0)
  refine ⟨d, hd, dc, fun z hz => ?_⟩
  rw [hd] at hz
  exact (congrArg Subtype.val (eq hz)).trans (ce hz)

variable (W : ∀ x, WindowOf p x (window p x))

include W

private lemma zero (x : T) : (0 : ℂ) ∈ (window p x).source := by
  rw [(W x).source]
  exact zero_circ (p x)

private lemma conv (x : T) : Convex ℝ (window p x).source := by
  rw [(W x).source]
  exact circ_cv _ _

private lemma uniq (hc : IsCoveringMap p) (x : T)
    {s : Set ℂ} (cv : Convex ℝ s) (sz : 0 ∈ s) (sub : s ⊆ (window p x).source)
    {f : ℂ → T} (fc : ContinuousOn f s) (fz : f 0 = x)
    (fe : ∀ z ∈ s, (p (f z) : ℂ) = (p x : ℂ) + z) :
    EqOn (window p x) f s :=
  hc.eqOn_of_comp_eqOn cv.isPreconnected
    ((window p x).continuousOn.mono sub) fc
    (fun _ hz => Subtype.ext (((W x).add _ (sub hz)).trans (fe _ hz).symm))
    sz ((W x).center.trans fz.symm)

private lemma natural
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {q : S → U} (V : ∀ x, WindowOf q x (window q x)) (hc : IsCoveringMap q)
    {f : T → S} (fc : Continuous f) (h : ∀ x, q (f x) = p x) (x : T) :
    EqOn (window q (f x)) (f ∘ window p x) (window p x).source := by
  refine uniq V hc _ (conv W x) (zero W x) ?_ (fc.comp_continuousOn (window p x).continuousOn)
    (congrArg f (W x).center) ?_
  · rw [(W x).source, (V _).source, h]
  · intro z hz
    rw [Function.comp_apply, h, h, (W x).add _ hz]

private lemma shift (hc : IsCoveringMap p) (x : T) {z w : ℂ}
    (hz : z ∈ (window p x).source) (hw : w ∈ (window p (window p x z)).source)
    (hs : z + w ∈ (window p x).source) :
    window p (window p x z) w = window p x (z + w) := by
  have h : z + 0 ∈ (window p x).source := by rwa [add_zero]
  refine uniq W hc _ ((conv W _).inter ((conv W x).translate_preimage_right z))
    ⟨zero W _, h⟩ inter_subset_left ((window p x).continuousOn.comp
      (show Continuous (fun u => z + u) by fun_prop).continuousOn (fun _ hm => hm.2)) ?_ ?_ ⟨hw, hs⟩
  · simp
  · intro u hu
    rw [Function.comp_apply, (W x).add _ hu.2, (W x).add _ hz, add_assoc]

private lemma recenter (x : T) :
    ∀ᶠ y in 𝓝 x, (p y : ℂ) - p x ∈ (window p x).source ∧ window p x ((p y : ℂ) - p x) = y := by
  have hx : x ∈ (window p x).target := by
    simpa only [(W x).center] using (window p x).map_source (zero W x)
  filter_upwards [(window p x).open_target.eventually_mem hx] with y hy
  have hy' := (window p x).map_target hy
  have e := (W x).add _ hy'
  rw [(window p x).right_inv hy] at e
  rw [e, add_sub_cancel_left]
  exact ⟨hy', (window p x).right_inv hy⟩

private lemma joint (hc : IsCoveringMap p) (x : T) {z : ℂ}
    (hz : z ∈ (window p x).source) :
    ContinuousAt (fun v : T × ℂ => window p v.1 v.2) (x, z) := by
  have pc : Continuous fun v : T × ℂ => (p v.1 : ℂ) :=
    (hc.continuous.comp continuous_fst).subtype_val
  have hd : Tendsto (fun v : T × ℂ => (p v.1 : ℂ) - p x + v.2) (𝓝 (x, z)) (𝓝 z) := by
    have e : Continuous fun v : T × ℂ => (p v.1 : ℂ) - p x + v.2 :=
      (pc.sub continuous_const).add continuous_snd
    simpa using e.tendsto (x, z)
  have neighborhood : IsOpen {v : T × ℂ | v.2 ∈ (window p v.1).source} := by
    simp only [(W _).source]
    exact (circ_open U).preimage (pc.prodMk continuous_snd)
  refine ((window p x).continuousAt hz).tendsto.comp hd |>.congr' ?_
  filter_upwards [hd.eventually ((window p x).open_source.eventually_mem hz),
    neighborhood.eventually_mem (x := (x, z)) hz,
    (continuous_fst.tendsto (x, z)).eventually (recenter W x)] with v hsum hw hr
  have step := shift W hc x hr.1 (w := v.2)
  rw [hr.2] at step
  exact (step hw hsum).symm

private lemma clear_of (hc : IsCoveringMap p) : Clear p where
  source x := (W x).source
  zero := zero W
  ball x _ hr := by
    rw [(W x).source]
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact (closedBall_subset_closedBall hz).trans hr
  center x := (W x).center
  add x := (W x).add _
  continuousAt := joint W hc
  deck_eq γ x _ hz := natural W W hc γ.val.continuous (deck_act γ) x hz
  shift := shift W hc
  shift_ev x z hz := by
    have hs : Tendsto (fun w => z + w) (𝓝 0) (𝓝 z) := by
      simpa using (show Continuous (fun w => z + w) by fun_prop).tendsto 0
    filter_upwards [hs.eventually ((window p x).open_source.eventually_mem hz),
      (window p (window p x z)).open_source.eventually_mem (zero W _)] with _ hu hw
    exact shift W hc x hz hw hu
  recenter := recenter W

omit W in
private lemma is_clear [Hull] (hp : Hol p) (hc : IsCoveringMap p) : Clear p :=
  clear_of (window_of hp hc) hc

end Lift

private lemma flip (h : Twins U a b l) : Twins U b a l :=
  ⟨h.right, h.left, (dist_comm a b) ▸ h.sep⟩

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] {p : T → U} (r : Roof p)

section Duo

private lemma win_spec (x : r.T) :
    (r.win x).source = (window r.b x).source ∧
    (r.win x : ℂ → r.cap.X) = r.cap.ι ∘ window r.b x := by
  -- Append cap inclusion to the window.
  let t := window r.b x
  have : ∃ t' : Tile r.cap.X, t'.source = t.source ∧
      (t' : ℂ → r.cap.X) = r.cap.ι ∘ t :=
    ⟨Tile.ofInjOn _ _ t.open_source (r.cap.embed.injective.injOn.comp t.injOn
        (mapsTo_univ _ _)) (fun _ hz => r.cap.hol.contMDiffAt.comp _ (t.hol hz)),
      rfl, rfl⟩
  exact Classical.epsilon_spec this

private lemma win_apply (x : r.T) (z : ℂ) :
    r.win x z = r.cap.ι (window r.b x z) :=
  congrFun (win_spec r x).2 z

variable (c : Clear r.b)

include c

private lemma sound {x : r.T} (hx : closedBall (r.b x : ℂ) (Real.exp l) ⊆ (U : Set ℂ))
    (γ : deck r.b) : (r.bin (γ.val x) l).sound := by
  change closedBall 0 (Real.exp l) ⊆ (r.win _).source
  rw [(win_spec ..).1]
  exact c.ball _ (by rw [deck_act γ]; exact hx)

private lemma disj [Hull] {x y : r.T}
    (hx : closedBall (r.b x : ℂ) (Real.exp l) ⊆ (U : Set ℂ))
    (hy : closedBall (r.b y : ℂ) (Real.exp l) ⊆ (U : Set ℂ))
    (γ δ : deck r.b)
    (h : (x = y ∧ γ ≠ δ) ∨ 2 * Real.exp l < dist (r.b x : ℂ) (r.b y : ℂ)) :
    Disjoint (r.bin (γ.val x) l).disk (r.bin (δ.val y) l).disk := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  replace e : r.win (γ.val x) z = r.win (δ.val y) w := e.symm
  rw [win_apply, win_apply, c.deck_eq _ _ (c.ball x hx hz),
    c.deck_eq _ _ (c.ball y hy hw)] at e
  replace e := r.cap.embed.injective e
  have pxe := c.add x (c.ball x hx hz)
  have pye := c.add y (c.ball y hy hw)
  have e' : (r.b x : ℂ) + z = (r.b y : ℂ) + w := by
    rw [← pxe, ← pye, ← deck_act γ, e, deck_act δ]
  rcases h with ⟨rfl, ne⟩|sep
  · obtain rfl := add_left_cancel e'
    exact ne (Hull.deck_ext r.b_reg e)
  · have gap := (closedBall_disjoint_closedBall (by rwa [← two_mul] : Real.exp l + Real.exp l <
        dist (r.b x : ℂ) (r.b y : ℂ)))
    change z ∈ closedBall 0 (Real.exp l) at hz
    change w ∈ closedBall 0 (Real.exp l) at hw
    have xz : (r.b x : ℂ) + z ∈ closedBall (r.b x : ℂ) (Real.exp l) := by
      simpa [mem_closedBall] using hz
    exact disjoint_left.mp gap xz (by rw [e']; simpa [mem_closedBall] using hw)

private lemma legal [Hull] {x y : r.T} (h : Twins U (r.b x) (r.b y) l) :
    Legal (r.duo x y l) := by
  constructor
  · rintro (i|i)
    · exact sound r c h.left i
    · exact sound r c h.right i
  · rintro (i|i) (j|j) ne
    · exact disj r c h.left h.left i j (Or.inl ⟨rfl, fun e => ne (congrArg _ e)⟩)
    · exact disj r c h.left h.right i j (Or.inr h.sep)
    · exact disj r c h.right h.left i j (Or.inr (flip h).sep)
    · exact disj r c h.right h.right i j (Or.inl ⟨rfl, fun e => ne (congrArg _ e)⟩)

end Duo

private lemma is_clean [Hull] [Hoist] : r.Clean := by
  have c := is_clear r.b_hol r.b_reg.cover
  refine ⟨c, fun x => (win_spec r x).1, win_apply r, fun h => legal r c h, ?_,
    Hoist.cap_conn _⟩
  have bin (x : r.T) (l : ℝ) : (r.bin x l).disk ⊆ range r.cap.ι := by
    rintro _ ⟨z, -, rfl⟩
    exact ⟨_, (win_apply r x z).symm⟩
  rintro _ _ _ (i|i) <;> exact bin _ _

section World

open Sail

/-- Finite-coordinate meromorphic reading through the affine chart of the sphere,
together with the non-pole assertion used in `World`. -/
public lemma land_meromorphic {f : ℂ → OnePoint ℂ} {z : ℂ} (hf : HolAt f z) :
    MeromorphicAt (land.symm ∘ f) z ∧
    ∀ c : ℂ, f z ≠ c →
      0 ≤ meromorphicOrderAt (fun w => (land.symm (f w) - c)⁻¹) z := by
  have hl (y : ℂ) : land.symm (y : OnePoint ℂ) = y :=
    land.left_inv (by simp)
  by_cases hi : f z = .infty
  · let k : ℂ → ℂ := sea.symm ∘ f
    have hm : f z ∈ sea.target := by simp [hi]
    have hk : AnalyticAt ℂ k z := holAt_iff_analyticAt.mp ((sea.hol_symm hm).comp z hf)
    have kz : k z = 0 := by
      unfold k
      rw [Function.comp_apply, hi, ← sea_zero, sea.left_inv (by simp)]
    have sea_eq : ∀ᶠ w in 𝓝 z, sea (k w) = f w :=
      hf.continuousAt.eventually (sea.eventually_right_inverse hm)
    rcases hk.eventually_eq_zero_or_eventually_ne_zero with kt|kn
    · -- image stays at infinity
      have ff : ∀ᶠ w in 𝓝 z, f w = .infty := by
        filter_upwards [sea_eq, kt] with w fw kw
        rw [← fw, kw, sea_zero]
      have hf' (g : OnePoint ℂ → ℂ) : AnalyticAt ℂ (g ∘ f) z :=
        (analyticAt_const (v := g .infty)).congr (ff.mono fun _ e => congrArg g e.symm)
      exact ⟨(hf' _).meromorphicAt,
        fun c _ => (hf' (fun y => (land.symm y - c)⁻¹)).meromorphicOrderAt_nonneg⟩
    · have inv_eq : ∀ᶠ w in 𝓝[≠] z, (k w)⁻¹ = land.symm (f w) := by
        filter_upwards [kn, sea_eq.filter_mono nhdsWithin_le_nhds] with w nw fw
        rw [← fw, sea_apply, invert_coe nw, hl]
      refine ⟨hk.meromorphicAt.inv.congr inv_eq, fun c _ => ?_⟩
      have e : (fun w => (land.symm (f w) - c)⁻¹) =ᶠ[𝓝[≠] z] (fun w => k w / (1 - c * k w)) := by
        filter_upwards [inv_eq, kn] with w ew nw
        rw [← ew, ← one_div (k w), div_sub' nw, inv_div, mul_comm _ c]
      rw [meromorphicOrderAt_congr e]
      have hg : AnalyticAt ℂ (fun w => k w / (1 - c * k w)) z :=
        hk.div (analyticAt_const.sub (analyticAt_const.mul hk)) (by simp [kz])
      exact hg.meromorphicOrderAt_nonneg
  · have hm : f z ∈ land.target := by simp [hi]
    have hg := holAt_iff_analyticAt.mp ((land.hol_symm hm).comp z hf)
    refine ⟨hg.meromorphicAt, fun c hc => ?_⟩
    have h : (land.symm ∘ f) z - c ≠ 0 := sub_ne_zero.mpr fun h =>
      hc ((land.right_inv hm).symm.trans (congrArg land h))
    exact ((hg.sub analyticAt_const).inv h).meromorphicOrderAt_nonneg

variable [Hull] [Hoist]

private lemma is_world (h : (U : Set ℂ)ᶜ.Finite) : r.World := by
  let k := Sail.cap U h
  obtain ⟨f, hf, -⟩ :=
    Hoist.prolong r.b_hol (Hull.proper_cover r.b_reg.cover r.b_finite) r.cap k
  have ex : ∃ g : r.cap.X → OnePoint ℂ, ∀ h', Prolong r.cap (Sail.cap U h') r.b g :=
    ⟨f, fun _ => hf⟩
  have pro : Prolong r.cap k r.b r.globe := Classical.epsilon_spec ex h
  have gh : Hol r.globe := pro.hol

  have fiber (x : r.T) (y : r.cap.X) :
      r.globe y = (r.b x : ℂ) ↔ ∃ γ : deck r.b, y = r.cap.ι (γ.val x) := by
    change r.globe y = k.ι (r.b x) ↔ _
    constructor
    · intro e
      obtain ⟨z, rfl⟩ := pro.clean y ⟨_, e.symm⟩
      obtain ⟨γ, he⟩ :=
        r.b_reg.transitive (k.embed.injective (e.symm.trans (pro.comm z)))
      exact ⟨γ, congrArg _ he.symm⟩
    · rintro ⟨γ, rfl⟩
      exact (pro.comm _).trans (congrArg _ (deck_act γ _))

  refine ⟨gh, fun x => ?_, fun t z hz => ?_, fun t z hz x neq => ?_, fiber⟩
  · have e : r.globe (r.cap.ι x) = land (r.b x) := pro.comm x
    rw [Roof.coord, e, land.left_inv (by simp)]
  · exact (land_meromorphic ((gh _).comp z (t.hol hz))).1
  · exact (land_meromorphic ((gh _).comp z (t.hol hz))).2 _
      (mt (fiber x (t z)).mp (not_exists.mpr neq))

end World

public theorem of_prerequisites [Hull] [Hoist] : Portage where
  edges_symm h := ⟨h.right, h.left, h.ball_right, h.ball_left, by rw [dist_comm]; exact h.sep⟩
  edges_mono {_ _ _ C D k} h hk le :=
    have e : Real.exp (-D*k) ≤ Real.exp (-C*k) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg le) hk)
    ⟨h.left.trans le, h.right.trans le, (ball_subset_ball e).trans h.ball_left,
      (ball_subset_ball e).trans h.ball_right, e.trans h.sep⟩
  twins h := across h.ball_left h.ball_right h.sep
  twins_symm := flip
  twins_mono h le :=
    have e := Real.exp_le_exp.mpr le
    ⟨(closedBall_subset_closedBall e).trans h.left, (closedBall_subset_closedBall e).trans h.right,
      lt_of_le_of_lt (by gcongr) h.sep⟩
  clear := is_clear
  clean r := is_clean r
  world r := is_world r
  through r hp hc x _ hz :=
    natural (window_of hp hc) (window_of r.b_hol r.b_reg.cover) r.b_reg.cover
      r.q_hol.continuous r.comm x hz

end Portage
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
