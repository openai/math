module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Plate
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.Card
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Palette
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CoverGrowth
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProof
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Jets


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
open Metric Set Filter _root_.Topology

private lemma finite_eval {A : Type} [CommRing A] [Algebra ℚ A] {x : A}
    (h : IsAlgebraic ℚ x) :
    (range fun σ : A →+* ℂ => σ x).Finite := by
  obtain ⟨p, hp, hz⟩ := h
  refine (p.aroots ℂ).toFinset.finite_toSet.subset ?_
  rintro _ ⟨σ,rfl⟩
  refine Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hp, ?_⟩)
  dsimp only
  rw [show σ x = σ.toRatAlgHom x from rfl, Polynomial.aeval_algHom_apply, hz, map_zero]

public theorem StageLines.of_prerequisites : StageLines := by
  intro _ V I a m stage i p j N s hs v hv y hy x hx
  obtain ⟨g,D,t⟩ := stage.track p
  refine (((t.shown j).lies N y (hy ▸ t.lands s hs)).base x).trans ?_
  rw [hy, ← RingHom.comp_apply, ← t.start, ← stage.zero]
  cases v
  · rw [hv rfl]
  have cont : ContinuousOn (fun z => g (a.place p z) x) (ball 0 m.size) :=
    fun z zm => (t.analytic _ (mem_ball_zero_iff.mp zm) _).continuousAt.continuousWithinAt
  have pre := (convex_ball (0:ℂ) m.size).isPreconnected.image _ cont
  refine pre.isDiscrete_iff_subsingleton.mp ?_ ⟨s, mem_ball_zero_iff.mpr hs, rfl⟩
    ⟨0, mem_ball_self m.size_pos, rfl⟩
  exact ((finite_eval (hx rfl)).subset (by rintro _ ⟨_,_,rfl⟩; exact ⟨_,rfl⟩)).isDiscrete

section
variable [Digit] {V : Chapel} {I : Type}

/-- Uniform bound in any marking over a compact family. -/
private lemma compact_bound
    (j : V.J) (N : ℕ) {D g fr} (h : (V.f j).ShownOn D g fr)
    {K : Set (V.T × ℂ)} (hk : IsCompact K)
    (dom : K ⊆ (V.f j).P.dom) (param : K ⊆ Prod.fst ⁻¹' D)
    (x : (V.f j).levels N) :
    ∃ C, ∀ y, (V.f j).P.co y ∈ K → ‖fr N y x‖ ≤ C := by
  refine hk.induction_on ⟨0, fun _ hy => hy.elim⟩ ?_ ?_ ?_
  · rintro _ _ sub ⟨C,b⟩; exact ⟨C, fun _ hx => b _ (sub hx)⟩
  · rintro _ _ ⟨C,b⟩ ⟨C',b'⟩
    exact ⟨max C C', fun _ hx => hx.elim (fun hy => le_max_of_le_left (b _ hy))
      (fun hy => le_max_of_le_right (b' _ hy))⟩
  intro z zm
  obtain ⟨y, rfl⟩ : z ∈ range (V.f j).P.co := (V.f j).P.exists_over (dom zm)
  obtain ⟨C,b⟩ := Finite.exists_le (fun k => ‖fr N y (((V.f j).levels N).act k x)‖ + 1)
  have bd : ∀ᶠ t in 𝓝 y, t ∈ (V.f j).P.base ⁻¹' D →
      ∀ k, ‖fr N t (((V.f j).levels N).act k x)‖ < C := by
    rw [← eventually_nhdsWithin_iff]
    exact eventually_all.mpr fun k => ((h.cont _ _ y (param zm)).norm).eventually
      (gt_mem_nhds ((lt_add_one _).trans_le (b k)))
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    ((V.f j).P.local_co.isOpenMap.image_mem_nhds bd)), C, ?_⟩
  rintro y' ⟨ym, t, good, eq⟩
  have td : (V.f j).P.base t ∈ D := param (eq.symm ▸ ym)
  rw [← h.change N t y' eq td]
  exact (good td _).le

variable {a : Hour V I} {i : I} {m : Stage V}

private def floorSet (j : V.J) (R M : ℝ) (p : a.Choice i) : Set (V.T × ℂ) :=
  ((a.place p '' closedBall 0 R) ×ˢ closedBall 0 (2*M)) ∩
    {z | ∀ d, M⁻¹ ≤ dist z.2 ((V.f j).hole d z.1)}

private lemma site_bound (stage : a.AdmissibleStage m) {R M : ℝ} (hR : R < m.size) (hM : 0 < M)
    (j : V.J) (N : ℕ) (x : (V.f j).levels N) (l : a.leaf.P i) :
    ∃ C, ∀ p : a.Choice i, p.site = l →
      ∀ y, (V.f j).P.co y ∈ floorSet j R M p → ‖(a.stop p).fr j N y x‖ ≤ C := by
  obtain ⟨p, rfl⟩ := Pick.site_surjective l
  obtain ⟨g,D,t⟩ := stage.track p
  have hk : IsCompact (floorSet j R M p) := by
    apply IsCompact.inter_right
    · exact ((isCompact_closedBall _ _).image_of_continuousOn
        ((stage.cont p).mono (closedBall_subset_ball hR))).prod (isCompact_closedBall _ _)
    · rw [ofPred_forall]
      exact isClosed_iInter fun d => isClosed_le continuous_const
        (continuous_snd.dist (((V.f j).cont d).comp continuous_fst))
  have dom : floorSet j R M p ⊆ (V.f j).P.dom :=
    fun z zm => ((V.f j).puncturedLine _ _).mpr fun d =>
      dist_pos.mp ((inv_pos.mpr hM).trans_le (zm.2 d))
  have param : floorSet j R M p ⊆ Prod.fst ⁻¹' D := by
    intro z zm; obtain ⟨s, hs, e⟩ := zm.1.1
    change z.1 ∈ D
    exact e ▸ t.lands s ((mem_closedBall_zero_iff.mp hs).trans_lt hR)
  obtain ⟨C,b⟩ := compact_bound j N (t.shown j) hk dom param x
  refine ⟨C, fun q eq => ?_⟩
  have ep : a.place q = a.place p := by ext s; simp only [Hour.place, Hour.stop, eq]
  simpa only [floorSet, ep, Hour.stop, eq] using b

variable [Finite I]

private lemma price_bound (stage : a.AdmissibleStage m) {R M : ℝ} (hR : R < m.size) (hM : 0 < M)
    (j : V.J) (N : ℕ) (l : List (qbar × (V.f j).levels N)) :
    ∃ C, ∀ i (p : a.Choice i) y, (V.f j).P.co y ∈ floorSet j R M p →
      ‖price p.σ ((a.stop p).fr j N y) l‖ ≤ C := by
  induction l with
  | nil => exact ⟨0, fun _ _ _ _ => by simp [price]⟩
  | cons x l ih =>
    obtain ⟨L,b⟩ := ih
    obtain ⟨A, hA⟩ := ((finite_eval (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x.1)).image norm).bddAbove
    choose C hC using fun i (s : a.leaf.P i) => site_bound stage hR hM j N x.2 s
    let : NumberField a.leaf.D := {}
    obtain ⟨B,hB⟩ := Finite.exists_le (fun s : Σ i, a.leaf.P i => C s.1 s.2)
    refine ⟨A*B + L, fun i p y hy => ?_⟩
    have s : ‖p.σ x.1‖ ≤ A := hA ⟨_, ⟨p.σ,rfl⟩,rfl⟩
    have t := (hC _ _ p rfl y hy).trans (hB ⟨_,p.site⟩)
    exact (norm_add_le ..).trans (add_le_add
      ((norm_mul ..).le.trans (mul_le_mul s t (norm_nonneg _) ((norm_nonneg _).trans s)))
      (b _ p y hy))

omit [Finite I] in
private lemma floor_mem {R M : ℝ} {p : a.Choice i}
    (j : V.J) {s : ℂ} (hs : ‖s‖ ≤ R)
    {q : ℂ} (hq : ‖q‖ ≤ M) {r : ℝ} (hr : r ≤ M)
    (hb : ∀ w ∈ ball q (r + M⁻¹), (a.place p s,w) ∈ (V.f j).P.dom)
    (w) (hw : w ∈ closedBall q r) :
    (a.place p s, w) ∈ floorSet j R M p := by
  refine ⟨⟨⟨s, mem_closedBall_zero_iff.mpr hs, rfl⟩, ?_⟩, fun d => ?_⟩
  · rw [← dist_zero_right] at hq
    exact (dist_triangle w q 0).trans (by linarith [mem_closedBall.mp hw])
  · let z := (V.f j).hole d (a.place p s)
    change M⁻¹ ≤ dist w z
    by_contra! h
    have zq : z ∈ ball q (r + M⁻¹) := (dist_triangle z w q).trans_lt (by
      rw [dist_comm z w]; linarith [mem_closedBall.mp hw])
    exact ((V.f j).puncturedLine _ _).mp (hb z zq) d rfl

end

open MarkedSystems Lift
open scoped Matrix.Norms.L2Operator

section Chart

variable {A G : Type} [CommRing A] [Group G] [Fintype G] {C : PuncturedLineData A} {T : Torsor C.B G}
    {a : A →+* ℂ} {pt : ℂ → T →+* ℂ}

omit [Fintype G] in
private lemma tune_affine {w : ℂ} (h : LoopPlot a pt w) (v : ℂ) :
    LoopPlot a (fun x => pt (w + v*x)) 0 := by
  let f (x : ℂ) := w + v*x
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have e : f 0 = w := by simp [f]
  refine ⟨?_, fun t => ?_, ?_⟩
  · exact hf.continuousAt.eventually (by rw [e]; exact h.pin)
  · exact ContinuousAt.comp (f := f) (g := fun x => pt x t) (by rw [e]; exact h.sit t) hf.continuousAt
  · exact AnalyticAt.comp (f := f) (g := fun x => pt x (coord C T)) (by rw [e]; exact h.move) hf

private lemma plate {L r H : ℝ} {z : Zoom} {fr : Kit C T} {σ : qbar →+* ℂ}
    {X : Type} [Fintype X] [DecidableEq X] (ρ : G →* Equiv.Perm X)
    (hL : 0 < L) (bounds : z.normalize = false → L⁻¹ ≤ r ∧ r ≤ L)
    (d : 4 * dist z.p z.q ≤ r)
    (coord_eq : ∀ w ∈ closedBall z.q r, ∀ᶠ v in 𝓝 w, pt v (coord C T) = v)
    (disk : ∀ w ∈ closedBall z.q r,
      LoopPlot a pt w ∧ fr.Sound (price σ (pt w)) ∧
      ‖fr.row ρ (price σ (pt w))‖ ≤ H ∧ ‖fr.col ρ (price σ (pt w))‖ ≤ H) :
    Plate L r H z
      (fun w => fr.row ρ (price σ (pt w))) (fun w => fr.col ρ (price σ (pt w)))
      z.δ (fr.col ρ (cut C T σ (pt z.p) z.s)) (fr.row ρ (cut C T σ (pt z.q) z.s)) := by
  have eq (w : ℂ) (wm : w ∈ closedBall z.q r) :
      ∀ᶠ x in 𝓝 (0:ℂ), pt (w + z.s*x) (coord C T) = pt (w + z.s*0) (coord C T) + z.s*x := by
    have h := coord_eq _ wm
    have t : Tendsto (fun x => w + z.s*x) (𝓝 0) (𝓝 w) := by
      simpa using (tendsto_id (x := 𝓝 (0:ℂ))).const_mul z.s |>.const_add w
    simp only [mul_zero, add_zero, h.self_of_nhds]
    exact t.eventually h
  refine ⟨Zoom.patch hL bounds d ?_, rfl, ?_, ?_⟩
  · intro w wm
    obtain ⟨t,s,br,bc⟩ := disk w wm
    exact ⟨⟨OAI.NumberTheory.Transcendence.Schanuel.Leakage.analyticAt_l2.mpr (t.row fr σ ρ), br⟩,
      ⟨OAI.NumberTheory.Transcendence.Schanuel.Leakage.analyticAt_l2.mpr (t.col fr σ ρ), bc⟩, keys.mul s ρ⟩
  · have m : z.p ∈ closedBall z.q r := mem_closedBall.mpr
      (by linarith [dist_nonneg (x := z.p) (y := z.q)])
    ext i j : 1
    simp only [Zoom.plot_src]
    simpa only [mul_zero, add_zero] using!
      ((tune_affine (disk _ m).1 z.s).col_expansion (eq _ m) σ fr ρ i j).symm
  · have m : z.q ∈ closedBall z.q r := mem_closedBall_self
      (le_trans (mul_nonneg (by norm_num) dist_nonneg) d)
    ext i j : 1
    simpa only [mul_zero, add_zero] using!
      ((tune_affine (disk _ m).1 z.s).row_expansion (eq _ m) σ fr ρ i j).symm

end Chart

private lemma rates [Digit] {V : Chapel} {I : Type} [Finite I] {a : Hour V I} {m : Stage V}
    (stage : a.AdmissibleStage m) {R M : ℝ} (hR : R < m.size) (hM : 0 < M)
    (j : V.J) (N : ℕ) (fr : Kit (V.f j).C ((V.f j).levels N)) :
    ∃ H > (0:ℝ), ∀ {i : I} (p : a.Choice i) y, (V.f j).P.co y ∈ floorSet j R M p →
      ∀ {X : Type} [Fintype X] [DecidableEq X] (ρ : (V.f j).group N →* Equiv.Perm X),
      ‖fr.row ρ (price p.σ ((a.stop p).fr j N y))‖ ≤ H ∧
      ‖fr.col ρ (price p.σ ((a.stop p).fr j N y))‖ ≤ H := by
  choose C hc using price_bound stage hR hM j N
  refine ⟨max 1 (max (∑ i, ∑ g, C (fr.F i g)) (∑ i, ∑ g, C (fr.F' i g))),
    by positivity, ?_⟩
  intro i p y hy X _ _ ρ
  obtain ⟨r,c⟩ := meter.blocks fr ρ (price p.σ ((a.stop p).fr j N y))
  constructor
  · exact le_max_of_le_right (le_max_of_le_left (r.trans (Finset.sum_le_sum
      fun _ _ => Finset.sum_le_sum fun _ _ => hc _ i p y hy)))
  · exact le_max_of_le_right (le_max_of_le_right (c.trans (Finset.sum_le_sum
      fun _ _ => Finset.sum_le_sum fun _ _ => hc _ i p y hy)))

public theorem PacketPlate.of_prerequisites (lines : StageLines) : PacketPlate := by
  intro _ V I _ a m stage R hR M hM j N fr vary ready
  obtain ⟨H,pos,b⟩ := rates stage hR hM j N fr
  refine ⟨H,pos,?_⟩
  intro i p s hs hv P x y r yM rM f path co L hL n bounds X _ _ ρ t z tzoom
  let ball' := ball z.q (r + M⁻¹)
  obtain ⟨g,D,tr⟩ := stage.track p
  have base {w} (wm : w ∈ ball') : P.base (f w) = a.place p s :=
    congrArg Prod.fst (co w wm)
  have param {w} (wm : w ∈ ball') : P.base (f w) ∈ D :=
    base wm ▸ tr.lands s (hs.trans_lt hR)
  have ce {w} (wm : w ∈ ball') : t (f w) (coord _ _) = w :=
    (((tr.shown j).lies N (f w) (param wm)).val).trans (congrArg Prod.snd (co w wm))
  have tz : tzoom = z := by
    have ex := ce path.mem_src
    have ey := ce path.mem_tgt
    rw [path.src] at ex
    rw [path.tgt] at ey
    exact congrArg₂ (fun u v => Zoom.mk u v n) ex ey
  refine ⟨tz, ?_⟩
  rw [tz]
  have sub : closedBall z.q r ⊆ ball' := closedBall_subset_ball path.room
  let pt (w) := t (f w)
  have cp : pt z.p = t x := congrArg t path.src
  have cq : pt z.q = t y := congrArg t path.tgt
  rw [← cp, ← cq]
  refine plate (a := g (a.place p s)) (pt := pt) ρ hL bounds path.short ?_ ?_
  · exact fun w hw => (isOpen_ball.eventually_mem (sub hw)).mono fun v vm => ce vm
  · intro w hw
    have bm := sub hw
    have fl : P.co (f w) ∈ floorSet j R M p := by
      rw [co w bm]
      exact floor_mem j hs yM rM
        (fun v h => co v h ▸ ((V.f j).P.loc (f v)).2) w hw
    refine ⟨⟨?_,fun u => ?_,?_⟩, (ready _ _ (lines stage p j N (hs.trans_lt hR)
      vary hv _ (base bm))).1, b p _ fl _⟩
    · filter_upwards [isOpen_ball.eventually_mem bm] with v vm
      rw [← base vm]
      exact RingHom.ext (((tr.shown j).lies N (f v) (param vm)).base)
    · exact (((tr.shown j).cont N u).comp path.cont (fun _ h => param h)).continuousAt
        (isOpen_ball.mem_nhds bm)
    · exact analyticAt_id.congr ((isOpen_ball.eventually_mem bm).mono fun v vm => (ce vm).symm)

/-! ## Wharf

Pulling a packet marking to a roof. Compare
`ShearCalibration.blanket` in `Kettle` (here need literal kernel).
-/

open SurfaceMetric MarkedSystems Matrix
open scoped UpperHalfPlane

private lemma buoy [Digit] [Hull] [Hoist]
    {A : Type} [CommRing A] {T : Type} [TopologicalSpace T]
    {F : UnmarkedBlock A T} {D g f} (shown : F.ShownOn D g f)
    {t} (td : t ∈ D) (z : HyperbolicMarking F.P t) (N : ℕ) :
    ∃ (r : Roof z.p) (e : Buoy F.C (F.levels N) (g t) r),
      (∀ x, e.eval (r.q x) = f N (z.loft.mark x)) ∧
      (∀ γ, e.ι (r.ψ γ) =
        GeneralLinearGroup.map (Int.castRingHom (DigitRing N)) (z.mon F.brass γ)) := by
  let : IsSurface ℍ := inferInstanceAs (IsSurface Kind.hyp.Plane)
  have reg : Reg z.p := Hull.model_reg z.fleet.toModel
  let ρ : deck z.p →* F.group N :=
    (GeneralLinearGroup.map (Int.castRingHom _)).comp (z.mon F.brass)
  let pt x := f N (z.loft.mark x)
  have mem x : F.P.base (z.loft.mark x) ∈ D := by rwa [z.loft.base]
  have act (γ : deck z.p) x :
      (F.levels N).push (ρ γ) (pt x) = pt (γ.val x) := by
    rw [show ρ γ = F.turn N _ _ (z.co_deck γ x) from
      congrArg (GeneralLinearGroup.map (Int.castRingHom (DigitRing N))) (z.mon_eq F.brass γ x)]
    exact shown.change N _ _ _ (mem x)
  refine buoy_of_equivariance reg (show Hol z.p from z.fleet.hol) z.fleet.cap ρ pt act ?_ ?_ ?_ ?_
  · intro x
    have h := shown.lies N _ (mem x)
    rw [z.loft.base] at h
    exact RingHom.ext h.base
  · exact fun x => (shown.lies N _ (mem x)).val.trans (z.loft.coord x)
  · intro y
    rw [F.puncturedLine]
    simp only [← fun d => shown.hole d t td]
    exact Subtype.forall
  · exact fun _ => (shown.cont N _).comp_continuous z.loft.continuous mem

public theorem Wharves.of_prerequisites [Hull] [Hoist] (lines : StageLines) (h : Anchorage) :
    Wharves := by
  intro _ V I a m stage i p j N s hs v hv z fr ready
  obtain ⟨g,D,t⟩ := stage.track p
  obtain ⟨r,e,mark,twist⟩ := buoy (t.shown j) (t.lands s hs) z N
  have live y : Live _ _ fr p.σ (e.eval y) := by
    obtain ⟨x,rfl⟩ := r.q_reg.surj y
    rw [mark]
    exact ready.live (lines stage p j N hs v hv _ (z.loft.base x))
  obtain ⟨b,read⟩ := h.reads e live
  exact ⟨⟨r,_,e,b,read,mark,twist⟩⟩

public theorem UniformBallast.of_prerequisites [Portage] : UniformBallast := by
  intro _ V I _ a m stage R hR j N fr L
  let r := Real.exp (-(L+1))
  have margin : r < Real.exp (-L) := Real.exp_lt_exp.mpr (by linarith)
  obtain ⟨M, Mbound, Mr, Mmin⟩ : ∃ M : ℝ, Real.exp L ≤ M ∧ r ≤ M ∧
      (Real.exp (-L) - r)⁻¹ ≤ M :=
    ⟨_, le_max_left _ _, le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..)⟩
  have pos := (Real.exp_pos _).trans_le Mbound
  have room := (inv_le_comm₀ (sub_pos.mpr margin) pos).mp Mmin
  obtain ⟨H,hH,c⟩ := rates stage hR pos j N fr
  refine ⟨H,hH,?_⟩
  intro i p s hs z w x y e X _ _ ρ
  let clear := (Portage.clean w.r).clear
  have local_bound (u : w.r.T) (hu : ‖(w.r.b u).val‖ ≤ Real.exp L)
      (sub : ball (w.r.b u).val (Real.exp (-L)) ⊆ ((V.f j).P.U (a.place p s) : Set ℂ))
      (v : ℂ) (hv : ‖v‖ ≤ r) :
      let x' := window w.r.b u v
      ‖w.e.row fr p.σ ρ x'‖ ≤ Real.exp H ∧ ‖w.e.col fr p.σ ρ x'‖ ≤ Real.exp H := by
    intro x'
    obtain ⟨x'',e'⟩ := w.r.q_reg.surj x'
    have fl : (V.f j).P.co (z.loft.mark x'') ∈ floorSet j R M p := by
      rw [z.loft.over, ← w.r.comm, e']
      apply floor_mem j hs (hu.trans Mbound) Mr (fun t ht => sub
        (ball_subset_ball (by linarith) ht))
      rw [clear.add u (clear.ball u ((closedBall_subset_ball margin).trans sub)
        (mem_closedBall_zero_iff.mpr hv))]
      simpa [dist_eq_norm] using hv
    rw [Buoy.row, Buoy.col, ← e', w.mark]
    have h : H ≤ Real.exp H := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp H)
    exact (c p _ fl ρ).imp (·.trans h) (·.trans h)
  exact ⟨fun v hv => (local_bound _ e.left e.ball_left v hv).2,
    fun v hv => (local_bound _ e.right e.ball_right v hv).1⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
