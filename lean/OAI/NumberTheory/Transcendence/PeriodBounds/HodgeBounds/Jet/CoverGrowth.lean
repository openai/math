module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Plate
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.Card
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.ShoreProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Norm
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.LoopProof


public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open Lift Metric Set Filter _root_.Topology
open scoped PowerSeries Matrix.Norms.L2Operator

section
variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]
    {z : Zoom} {L a H : ℝ}
    {f : ℂ → Matrix X V ℂ} {g : ℂ → Matrix V X ℂ}

lemma Zoom.patch (hl : 0 < L)
    (ha : z.normalize = false → L⁻¹ ≤ a ∧ a ≤ L)
    (d : 4 * dist z.p z.q ≤ a)
    (disk : ∀ w ∈ closedBall z.q a,
      (AnalyticAt ℂ f w ∧ ‖f w‖ ≤ H) ∧ (AnalyticAt ℂ g w ∧ ‖g w‖ ≤ H) ∧ f w * g w = 1) :
    Patch (max L 4) (z.radius a) H z.δ (f ∘ z.plot) (g ∘ z.plot) := by
  refine ⟨by positivity, ?_, ?_, short d, ?_⟩
  · cases e : z.normalize
    · simpa [radius, e] using (inv_anti₀ hl (le_max_left L 4)).trans (ha e).1
    · simpa [radius, e] using (inv_anti₀ (by norm_num) (le_max_right L 4)).trans
        (by norm_num : (4:ℝ)⁻¹ ≤ 4)
  · cases e : z.normalize
    · simpa [radius, e] using (ha e).2.trans (le_max_left L 4)
    · simp [radius, e]
  · intro w hw
    obtain ⟨⟨af, bf⟩, ⟨ag, bg⟩, prod⟩ := disk _ (maps d hw)
    have hp : AnalyticAt ℂ z.plot w :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact ⟨⟨af.comp hp, bf⟩, ⟨ag.comp hp, bg⟩, prod⟩

end

private lemma accuracy (h : Short) (L : ℝ) :
    ∀ᶠ c₁ : ℕ in atTop,
      ∀ {a H : ℝ} {z : Zoom}
        {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]
        {f : ℂ → Matrix X V ℂ} {g : ℂ → Matrix V X ℂ}
        {δ A B}, Plate L a H z f g δ A B →
        ∀ d : ℕ, ‖gate d (c₁*d) δ A B - 1‖ ≤ 2 * (H + 1)^2 * Real.exp (-d) := by
  filter_upwards [h.accuracy (max L 4) 1] with c₁ hc
  intro a H z X V _ _ _ _ f g δ A B hp d
  rw [hp.shift, hp.source, hp.target]
  simpa only [neg_one_mul] using! hc hp.patch d

theorem EdgeShort.of_prerequisites (e : EdgePlate) (h : Short) : EdgeShort := by
  intro L hL
  filter_upwards [accuracy h L] with c₁ hc
  intro U S _ _ p r b K hK discs
  obtain ⟨H, pos, ok⟩ := e b hK discs
  refine ⟨2 * (H + 1)^2, by positivity, ?_⟩
  intro x y a mem edge n bounds X V _ _ _ _ ρ F G cover d
  obtain ⟨_, _, path, base⟩ := edge.path
  exact hc (ok mem path base hL n bounds cover) d

theorem PacketShort.of_prerequisites (e : PacketPlate) (h : Short) : PacketShort := by
  intro L hL
  filter_upwards [accuracy h L] with c₁ hc
  intro _ V I _ a m stage R hR M hM j N fr vary ready
  obtain ⟨H, pos, ok⟩ := e stage hR hM j N fr ready
  refine ⟨2 * (H + 1)^2, by positivity, ?_⟩
  intro i p s hs hv x y r dash n bounds X _ _ ρ d
  obtain ⟨_, path, base⟩ := dash.path hM
  exact hc (ok p hs hv dash.norm_le dash.bound path base hL n bounds ρ).2 d

open SurfaceMetric TopologicalSpace

variable {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {p : S → U} {r : Roof p}

private lemma compact {K : Set ℂ} (hk : IsCompact K) (hu : K ⊆ (U : Set ℂ)) :
    IsCompact ({x | (r.b x).val ∈ K} : Set r.T) := by
  have h : IsProperMap r.b := Curves.FinCovering.proper ⟨r.b_reg.cover, r.b_finite⟩
  refine h.isCompact_preimage (K := Subtype.val ⁻¹' K) ?_
  apply U.isOpenEmbedding'.isInducing.isCompact_iff.mpr
  rwa [image_preimage_eq_of_subset (by simpa using hu)]

private lemma compactUnion {K : Set (ℂ × ℝ)} (hk : IsCompact K) :
    IsCompact {w : ℂ | ∃ z ∈ K, w ∈ closedBall z.1 z.2} := by
  obtain ⟨B, hB⟩ := hk.bddAbove_image
    (continuous_fst.norm.add continuous_snd).continuousOn
  have k := (hk.prod (isCompact_closedBall (0 : ℂ) B)).inter_right
    (isClosed_le (continuous_snd.dist continuous_fst.fst) continuous_fst.snd)
  convert k.image continuous_snd using 1
  ext w
  constructor
  · rintro ⟨z, zk, wz⟩
    refine ⟨(z, w), ⟨⟨zk, ?_⟩, wz⟩, rfl⟩
    calc
      dist w 0 ≤ _ := dist_triangle w z.1 0
      _ ≤ _ := add_le_add_left (mem_closedBall.mp wz) _
      _ ≤ B := by rw [dist_zero_right, add_comm]; exact hB ⟨z, zk, rfl⟩
  · rintro ⟨⟨z,w⟩,h,rfl⟩; exact ⟨z,h.1.1,h.2⟩

section

private lemma af_mast [Portage] {X V : Type} [Fintype X] [Fintype V] [DecidableEq V]
    {f : ℂ → r.T} {z : ℂ} (hc : ContinuousAt f z)
    (hb : ∀ᶠ w in 𝓝 z, (r.b (f w)).val = w)
    {P : ℕ} {F : r.T → Matrix X V ℂ} (h : Mast r P F) :
    AnalyticAt ℂ (F ∘ f) z := by
  have af0 : AnalyticAt ℂ (spool r (f z) 1 F) (z-z) := by
    simpa using h.af (f z) 1
  have af : AnalyticAt ℂ (fun w => spool r (f z) 1 F (w-z)) z :=
    af0.comp (f := fun w => w-z) (analyticAt_id.sub analyticAt_const)
  refine af.congr ?_
  filter_upwards [hb, hc.eventually ((isClear r).recenter (f z))] with w hw hw'
  rw [hw, hb.self_of_nhds] at hw'
  rw [spool, one_mul, hw'.2]
  rfl

private lemma plot_ink {X V : Type} {f : ℂ → r.T} {z : ℂ}
    (hc : ContinuousAt f z) (hb : ∀ᶠ w in 𝓝 z, (r.b (f w)).val = w)
    (s : ℂ) (F : r.T → Matrix X V ℂ) :
    ink r (f z) s F = expansion (fun w => F (f (z + s*w))) := by
  have lim : Tendsto (fun w => z + s*w) (𝓝 0) (𝓝 z) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℂ))).const_mul s |>.const_add z
  ext i j : 1
  exact ink_eq (hc.tendsto.comp lim)
    (by rw [hb.self_of_nhds]; exact lim.eventually hb)

end

private lemma bounded {b : Badge r} {X V : Type} [Fintype X] [Fintype V]
    [DecidableEq X] [DecidableEq V]
    {ρ} {F : r.T → Matrix X V ℂ} {G}
    (h : b.Covers ρ F G) {J} (hj : IsCompact J) {B} (hB : b.bound J ≤ B) {x} (hx : x ∈ J) :
    ‖F x‖ ≤ B ∧ ‖G x‖ ≤ B :=
  let t := (h.le hj x hx).trans hB
  ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans t,
    (le_add_of_nonneg_left (norm_nonneg _)).trans t⟩
theorem EdgePlate.of_prerequisites [Portage] : EdgePlate := by
  intro U S _ _ p r b K hK hu
  let J := {x | (r.b x).val ∈ {w | ∃ z ∈ K, w ∈ closedBall z.1 z.2}}
  have hJ : IsCompact J := compact (compactUnion hK) (by
    rintro w ⟨z, zm, wm⟩; exact hu z zm wm)
  refine ⟨max (b.bound J) 1, by positivity, ?_⟩
  intro x y a mem c f path base L hL n bounds X V _ _ _ _ ρ F G cover z
  have hc {w} (wm : w ∈ ball (r.b y).val c) : ContinuousAt f w :=
    path.cont.continuousAt (isOpen_ball.mem_nhds wm)
  have hb {w} (wm : w ∈ ball (r.b y).val c) :
      ∀ᶠ v in 𝓝 w, (r.b (f v)).val = v :=
    (isOpen_ball.eventually_mem wm).mono fun v vm => base v vm
  refine ⟨Zoom.patch hL bounds path.short ?_, rfl, ?_, ?_⟩
  · intro w wa
    have wm := closedBall_subset_ball path.room wa
    have hw : f w ∈ J := ⟨_, mem, by rw [base w wm]; exact wa⟩
    have bd := bounded cover hJ (le_max_left _ 1) hw
    exact ⟨⟨af_mast (hc wm) (hb wm) cover.rig.mastF, bd.1⟩,
      ⟨af_mast (hc wm) (hb wm) cover.rig.mastG, bd.2⟩, cover.rig.rightInv _⟩
  · simp only [Zoom.plot_src]
    simpa only [path.src] using! plot_ink (hc path.mem_src) (hb path.mem_src) z.s G
  · simpa only [path.tgt] using! plot_ink (hc path.mem_tgt) (hb path.mem_tgt) z.s F

theorem EdgeExists.of_prerequisites [Portage] : EdgeExists := by
  intro U S _ _ p r x y a d mem
  have an := (mul_nonneg (by norm_num) dist_nonneg).trans d
  obtain ⟨ε, e, sub⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open U.2 mem
  rw [cthickening_closedBall e.le an] at sub
  have k := isClear r
  let f (w : ℂ) := window r.b y (w - (r.b y).val)
  have src {w} (wm : w ∈ ball (r.b y).val (ε+a)) :
      w - (r.b y).val ∈ (window r.b y).source :=
    k.ball y sub (by simpa [mem_closedBall, ← dist_eq_norm] using (mem_ball.mp wm).le)
  have hb {w} (wm : w ∈ ball (r.b y).val (ε+a)) : (r.b (f w)).val = w := by
    rw [k.add y (src wm)]
    abel
  have xm : (r.b x).val ∈ ball (r.b y).val (ε+a) := mem_ball.mpr (by linarith)
  obtain ⟨γ, hγ⟩ := r.b_reg.transitive (Subtype.ext (hb xm) : r.b (f _) = r.b x)
  refine ⟨γ.val y, γ⁻¹, γ.val.symm_apply_apply y, γ.2 y, ?_⟩
  unfold Edge
  rw [γ.2 y]
  refine ⟨d, ε+a, by linarith, γ.val ∘ f, ?_, ?_, hγ, ?_⟩
  · exact γ.val.continuous.comp_continuousOn (fun w wm =>
      (((window r.b y).continuousAt (src wm)).comp (f := fun w : ℂ => w - (r.b y).val)
        (continuousAt_id.sub continuousAt_const)).continuousWithinAt)
  · intro w wm; rw [Function.comp_apply, γ.2, hb wm]
  · simp [f, k.center]

open Real (exp)

theorem PierBounds.of_prerequisites [Portage] : PierBounds := by
  intro U S _ _ p r b K hK hu
  obtain ⟨D, hD⟩ := isBounded_iff.mp hK.isBounded
  obtain ⟨ε, e, room⟩ := hK.exists_cthickening_subset_open U.2 hu
  let J := {x | (r.b x).val ∈ cthickening ε K}
  have hJ : IsCompact J := compact hK.cthickening room
  let H := max (b.bound J) 1
  have hH : 0 < H := by unfold H; positivity
  have ht : Tendsto (fun L => max D 1 * exp (-L)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (max D 1)
  obtain ⟨L, hL, small⟩ := ((eventually_gt_atTop (max D 1)).and (ht.eventually (gt_mem_nhds e))).exists
  have hL0 : 0 < L := lt_trans (by positivity) hL
  have diam : max D 1 ≤ exp L := hL.le.trans (Real.add_one_le_exp _ |>.trans' (by linarith))
  refine ⟨2*H + (6+3*L), by positivity, ?_⟩
  intro x y xk yk X V _ _ _ _ ρ F G cover n d m
  let z : Zoom := ⟨(r.b x).val, (r.b y).val, n⟩
  have hd : ‖z.δ‖ ≤ max D 1 ∧ ‖z.s‖ ≤ max D 1 := by
    have h : ‖z.q - z.p‖ ≤ max D 1 :=
      dist_eq_norm z.q z.p ▸ (hD yk xk).trans (le_max_left ..)
    unfold Zoom.δ Zoom.s
    split <;> simp [h]
  have both (u) (uk : (r.b u).val ∈ K) (w : ℂ) (hw : dist w 0 ≤ exp (-L)) :
      z.s * w ∈ (window r.b u).source ∧
      ‖spool r u z.s F w‖ ≤ exp H ∧ ‖spool r u z.s G w‖ ≤ exp H := by
    rw [dist_zero_right] at hw
    have d : ‖z.s*w‖ ≤ ε := by
      rw [norm_mul]
      exact (mul_le_mul hd.2 hw (by positivity) (by positivity)).trans small.le
    have ball := closedBall_subset_cthickening uk ε
    have ws := (isClear r).ball u (ball.trans room) (mem_closedBall_zero_iff.mpr d)
    refine ⟨ws, bounded cover hJ ?_ (ball ?_)⟩
    · exact (le_max_left _ 1).trans (Real.add_one_le_exp H |>.trans' (by linarith))
    · rwa [(isClear r).add u ws, mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  change ‖gate d m z.δ (ink r x z.s G) (ink r y z.s F)‖ ≤ _
  rw [ink_spool, ink_spool]
  refine (norm_gate (H := H) d m hL0.le (hd.1.trans diam) ?_ ?_).trans ?_
  · intro w hw
    obtain ⟨ws, -, bound⟩ := both x xk w hw
    exact ⟨cover.rig.mastG.analytic ws, bound⟩
  · intro w hw
    obtain ⟨ws, bound, -⟩ := both y yk w hw
    exact ⟨cover.rig.mastF.analytic ws, bound⟩
  · apply Real.exp_le_exp.mpr
    nlinarith only [hH, hL0, Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) m]

/-! ## Trivial representation calculation -/

open Matrix
open scoped Kronecker

-- Variant of hor_as_turn in LocalEstimates/Skiff/CrossingProof
-- (and the final calculation uses their basis_eval calculation).
private lemma hor0 (R : Type) [DecidableEq R] (d : ℕ) (z : ℂ) :
    hor R d z = (onModes R (translateMat 1 d z)).submatrix (fun i => (i,0)) id := by
  ext
  simp [hor, onModes, translateMat_apply, mul_comm]

public theorem constantDye : ConstantDye := by
  intro Ω S _ _ p r U V _ _ _ _ A B he x y d m h F G
  have kb : ink r y 1 F = B.map PowerSeries.C := by ext : 1; simp [ink, F]
  have ka : ink r x 1 G = A.map PowerSeries.C := by ext : 1; simp [ink, G]
  have dy z : dye d (ink r x 1 G) z = A * hor U d z := by
    rw [dye, ka, jetMat_C]
    ext i ⟨j,k⟩
    simp [hor, Matrix.mul_apply, Fintype.sum_prod_type, one_apply, mul_comm]
  refine ⟨dy, fun w => ?_, fun z => ?_⟩
  · rw [canvas, dy, div_one]
    dsimp only [F]
    rw [← Matrix.mul_assoc, he, Matrix.one_mul]
  · rw [tack, ka, kb, weave_const, he, div_one, div_one, Lift.turn_one, hor0, hor0]
    change (onModes U (translateMat 1 m z) * onModes U
      (translateMat m d (slip r x y))).submatrix (fun i => (i,0)) id = _
    rw [onModes_mul, translateMat_mul h, add_comm]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

end

/-!
# Scaling the loop estimates

Consumes the uniform bounds of `LoopProof`. Comparable also to
`PrefixActions` (application with fuel and ultrafilter) and `Quiver`
(leakage syntax).
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open Real Equiv Matrix Filter
open scoped Matrix.Norms.L2Operator

public theorem LoopError.of_prerequisites : LoopError := loopError

public theorem LoopScaling.of_prerequisites : LoopScaling where
  wide l c K h f hK hh hf := by
    obtain ⟨c',hc',b⟩ := loopGrowth l
    let D := K * (1 + 2*h + c*(2*h))
    refine ⟨f * (c' * (D+1)), ?_⟩
    intro v hv hv' d hd X Y _ _ _ _ A B s t
    obtain ⟨u,w⟩ := b (by unfold rate; positivity) s t
    have g : v * rate K d (c*d) ≤ D := calc
      _ = K * (v + v*d + c*(v*d)) := by unfold rate; push_cast; ring
      _ ≤ D := by unfold D; gcongr
    have test {x : ℝ} (hx : |x| ≤ c' * (rate K d (c*d) + 1)) :
        |v*f*x| ≤ f * (c' * (D+1)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ v*f)]
      grw [hx]
      calc
        _ = f * (c' * (v * rate K d (c*d) + v)) := by ring
        _ ≤ _ := by gcongr
    exact ⟨test u,test w⟩
  short l K h f hK hh hf := by
    obtain ⟨C,hC,b⟩ := loopError K hK l
    refine ⟨h/2, by positivity, fun ε hε =>
      ⟨min ((h/2)/C) (ε/(f*C+1)), by positivity, ?_⟩⟩
    intro v hv hv' d dh X Y _ _ _ _ A B p s t
    obtain ⟨u,w,r,o⟩ := b (by positivity) s t
    obtain ⟨hv₁,hv₂⟩ := lt_min_iff.mp hv'
    have g : C * exp (-d) ≤ exp (-(h/2)/v) := by
      grw [show C ≤ exp C by linarith only [add_one_le_exp C], ← exp_add]
      exact exp_le_exp.mpr ((le_div_iff₀ hv).mpr (by linarith only [dh, (lt_div_iff₀ hC).mp hv₁]))
    have test {x : ℝ} (hx : |x| ≤ C * exp (-d)) : |v*f*x| ≤ ε := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ v*f)]
      grw [hx, exp_le_one_iff.mpr (by simp : -(d : ℝ) ≤ 0)]
      linarith only [hv,(lt_div_iff₀ (by positivity)).mp hv₂]
    exact ⟨u.trans g,w.trans g,test r,test o⟩
  step a b _ _ le _ _ _ h := by
    rw [l2_opNorm_reindex]
    exact h.trans (by unfold rate; gcongr)
  perm σ _ hK d m := σ.norm_pmat_le.trans (one_le_exp (by unfold rate; positivity))
  click a b _ _ _ le A h p := by
    have e : reindex b a 1 = (a.symm.trans b).pmat ℂ := by
      rw [reindex_pmat,Matrix.mul_one,pmat_trans]
    rw [Click, mul_inv_cancel_right, ← e]
    rw [show reindex b a A - reindex b a 1 = reindex b a (A-1) from rfl, l2_opNorm_reindex]
    exact h.trans (by gcongr)
  cast σ _ hK d p := by
    rw [Click,mul_inv_cancel_right,sub_self,norm_zero]
    positivity
  scale n := by
    refine ⟨(√2)^n, by positivity, fun δ hδ => ?_⟩
    filter_upwards [eventually_gt_atTop 0, (Lift.lambda_tendsto n).eventually (gt_mem_nhds hδ)] with B h h'
    exact ⟨Lift.lambda_pos n h, h', by rw [Lift.lambda_eq, div_mul_cancel₀ _ (by positivity)]⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
