module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Continuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.Card
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.NegativeSectionProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Norm

/-! # Sounding — proof -/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
open SurfaceMetric Filter Topology TopologicalSpace Metric Matrix
open Real (exp)
open scoped Matrix.Norms.L2Operator

variable {L L' l : ℝ} {Ω : Opens ℂ} {a b : ℂ}

public section

lemma Shallow.ne (h : Shallow L a) : a ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans_le h.1)

lemma Shallow.inv (h : Shallow L a) : Shallow L a⁻¹ := by
  constructor
  · rw [Real.exp_neg, norm_inv]
    exact inv_anti₀ (norm_pos_iff.mpr h.ne) h.2
  · rw [norm_inv, ← neg_neg L, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) h.1

lemma Shallow.mul (h : Shallow L a) (k : Shallow L' b) : Shallow (L + L') (a*b) := by
  constructor
  · rw [norm_mul, neg_add, Real.exp_add]
    exact mul_le_mul h.1 k.1 (Real.exp_nonneg _) (norm_nonneg _)
  · rw [norm_mul, Real.exp_add]
    exact mul_le_mul h.2 k.2 (norm_nonneg _) (Real.exp_nonneg _)

lemma Shallow.div (h : Shallow L a) (k : Shallow L' b) : Shallow (L+L') (a/b) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv

lemma shallow_exp (h : |l| ≤ L) : Shallow L (exp l) := by
  simpa [Shallow] using abs_le.mp h

lemma Shallow.safe (h : Shallow L a) (hL : 1 ≤ L) (n : Bool) :
    (direction n a).Safe L := by
  have u := shallow_exp (l := 0) (L := L) (by simp; linarith)
  rw [Real.exp_zero, Complex.ofReal_one] at u
  cases n
  · exact ⟨u,u,(norm_neg _).trans_le h.2⟩
  · exact ⟨h,h,(norm_neg _).trans_le u.2⟩

lemma Seaway.pos (h : Seaway Ω a b L) : 0 < L :=
  lt_of_lt_of_le zero_lt_one h.one

lemma seaway_of_edges {C k : ℝ} (h : Edges Ω a b C k) (hk : 1 ≤ k) (hL : (1+C)*k ≤ L) :
    Seaway Ω a b L := by
  have c := (norm_nonneg _).trans h.left
  have l : C + 1 ≤ L := by nlinarith
  have bnd : C + C ≤ exp L := by
    refine le_trans ?_ (Real.exp_le_exp.mpr l)
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp C, Real.add_one_le_exp 1]
  have bound : C ≤ exp L := by linarith
  have lo : exp (-L) ≤ exp (-C*k) := Real.exp_le_exp.mpr (by linarith)
  refine ⟨by linarith, h.left.trans bound, h.right.trans bound,
    (ball_subset_ball lo).trans h.ball_left, (ball_subset_ball lo).trans h.ball_right,
    ?_, (norm_sub_le ..).trans ((add_le_add h.right h.left).trans bnd)⟩
  rw [← dist_eq_norm, dist_comm]
  exact lo.trans h.sep

lemma Seaway.stable (h : Seaway Ω a b L) (larger : L < L') :
    ∀ᶠ z : ℂ × ℂ in 𝓝 (a,b), Seaway Ω z.1 z.2 L' := by
  have hi := Real.exp_lt_exp.mpr larger
  have lo := Real.exp_lt_exp.mpr (neg_lt_neg larger)
  have fa : Tendsto Prod.fst (𝓝 (a,b)) (𝓝 a) := continuous_fst.continuousAt
  have fb : Tendsto Prod.snd (𝓝 (a,b)) (𝓝 b) := continuous_snd.continuousAt
  have sp := (fb.sub fa).norm
  filter_upwards [
    fa.norm.eventually (gt_mem_nhds (h.left.trans_lt hi)),
    fb.norm.eventually (gt_mem_nhds (h.right.trans_lt hi)),
    fa.eventually (ball_mem_nhds _ (sub_pos.mpr lo)),
    fb.eventually (ball_mem_nhds _ (sub_pos.mpr lo)),
    sp.eventually (Icc_mem_nhds (lo.trans_le h.span.1) (h.span.2.trans_lt hi))] with z x y p q s
  exact ⟨h.one.trans larger.le, x.le, y.le,
    (ball_subset_ball' (by linarith)).trans h.ball_left,
    (ball_subset_ball' (by linarith)).trans h.ball_right, s⟩

end

/-- Compact bag inside Ω. -/
public lemma inner_bag (Ω : Opens ℂ) (R : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ K : Set Ω, IsCompact K ∧ ∀ x : Ω,
      ‖(x : ℂ)‖ ≤ R → ball x.val d ⊆ (Ω : Set ℂ) → x ∈ K := by
  let W := closedBall (0 : ℂ) R ∩ (thickening d (Ω : Set ℂ)ᶜ)ᶜ
  refine ⟨Subtype.val ⁻¹' W, ?_, ?_⟩
  · rw [Ω.isOpenEmbedding'.isEmbedding.isCompact_iff, Set.image_preimage_eq_of_subset]
    · exact (isCompact_closedBall ..).inter_right isOpen_thickening.isClosed_compl
    · rw [Subtype.range_val]
      exact fun _ h => not_not.mp fun hn => h.2 (self_subset_thickening hd _ hn)
  · intro x hx hi
    refine ⟨mem_closedBall_zero_iff.mpr hx, fun h => ?_⟩
    obtain ⟨z, hz, hz'⟩ := mem_thickening_iff.mp h
    exact hz (hi (mem_ball'.mpr hz'))

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
  {r : Roof p} {x y : r.T}

public lemma room_mem [Portage] {z : ℂ} (room : ball (r.b x).val (exp (-L)) ⊆ (Ω : Set ℂ))
    (hz : ‖z‖ ≤ exp (-(L+1))) : z ∈ (window r.b x).source := by
  rw [(isClear r).source]
  exact (closedBall_subset_ball (hz.trans_lt (Real.exp_lt_exp.mpr (by linarith)))).trans room

public lemma room_bag (Ω : Opens ℂ) (L : ℝ) :
    ∃ K : Set Ω, IsCompact K ∧ ∀ a : ℂ, ‖a‖ ≤ exp L →
      ball a (exp (-L)) ⊆ (Ω : Set ℂ) → ∀ z : Ω, dist z.val a ≤ exp (-(L+1)) → z ∈ K := by
  let d := exp (-(L+1))
  obtain ⟨K, hk, h⟩ := inner_bag Ω (d + exp L) (d := exp (-L) - exp (-(L+1)))
    (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  refine ⟨K, hk, fun a ha hi z hz => h z ?_ ((ball_subset_ball' (by linarith)).trans hi)⟩
  rw [← dist_zero_right] at ha ⊢
  exact (dist_triangle z.val a 0).trans (add_le_add hz ha)

lemma ballast [Portage] [Hull] (b : Badge r) (L : ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {x y : r.T}, Seaway Ω (r.b x) (r.b y) L →
      ∀ {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
        {ρ} {F : r.T → Matrix U V ℂ} {G : r.T → Matrix V U ℂ},
      b.Covers ρ F G → Ballast r x y L H F G := by
  obtain ⟨K, hk, h⟩ := room_bag Ω L
  have pk := (Hull.proper_cover r.b_reg.cover r.b_finite).isCompact_preimage hk
  let H := max (b.bound (r.b ⁻¹' K)) 0
  have hb : b.bound (r.b ⁻¹' K) ≤ exp H :=
    (le_max_left ..).trans (by linarith [Real.add_one_le_exp H])
  refine ⟨H, le_max_right .., ?_⟩
  intro x y e U V _ _ _ _ ρ F G cov
  constructor
  · intro z hz
    refine (le_add_of_nonneg_left (norm_nonneg _)).trans ((cov.le pk _ ?_).trans hb)
    apply h _ e.left e.ball_left
    rwa [(isClear r).add _ (room_mem e.ball_left hz), dist_eq_norm, add_sub_cancel_left]
  · intro z hz
    refine (le_add_of_nonneg_right (norm_nonneg _)).trans ((cov.le pk _ ?_).trans hb)
    apply h _ e.right e.ball_right
    rwa [(isClear r).add _ (room_mem e.ball_right hz), dist_eq_norm, add_sub_cancel_left]

variable {s t z δ : ℂ}

lemma room_small (hL : 1 ≤ L) (ht : Shallow L t) (hz : dist z 0 ≤ exp (-(3*L))) :
    ‖t*z‖ ≤ exp (-(L+1)) := by
  rw [norm_mul]
  rw [dist_zero_right] at hz
  refine (mul_le_mul ht.2 hz (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

lemma quotient_small (hL : 1 ≤ L) (hδ : Shallow L δ)
    (hs : Shallow L s) (ht : Shallow L t) (hz : dist z 0 ≤ exp (-(3*L))) :
    Shallow (3*L) ((δ + t*z)/s) := by
  have gap (u : ℝ) : 2 * exp u ≤ exp (u+1) := by
    rw [Real.exp_add, mul_comm]
    gcongr
    linarith [Real.add_one_le_exp 1]
  rw [show 3*L = (L+L)+L by ring]
  refine Shallow.div ?_ hs
  have hz' := room_small hL ht hz
  constructor
  · refine (Real.exp_le_exp.mpr (show -(L+L) ≤ -(L+1) by linarith)).trans ?_
    have g := gap (-(L+1))
    rw [show -(L+1)+1 = -L by ring] at g
    have h := norm_sub_le (δ + t*z) (t*z)
    rw [add_sub_cancel_right] at h
    linarith [hδ.1]
  · calc
      _ ≤ ‖δ‖ + ‖t*z‖ := norm_add_le ..
      _ ≤ exp L + exp L :=
        add_le_add hδ.2 (hz'.trans (Real.exp_le_exp.mpr (by linarith)))
      _ ≤ exp (L+1) := by rw [← two_mul]; exact gap L
      _ ≤ _ := by gcongr

open OAI.NumberTheory.Transcendence.Schanuel.Meromorphic (Disk)
open OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets (mul_exp)

variable {d m : ℕ}
  {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

open PowerSeries in
def scalarJet (m : ℕ) (f : ℂ → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  of fun i j => coeff i.val (taylorSeries 0 f * X ^ j.val)

omit [Fintype U] in
lemma scalarJet_eq (m : ℕ) (f : ℂ → ℂ) :
    onModes U (scalarJet m f) =
      jetMat m (expansion (fun z => f z • (1 : Matrix U U ℂ))) := by
  have zz : taylorSeries 0 (fun _ => 0) = 0 := taylorSeries_zero _
  ext i j
  by_cases h : i.1 = j.1 <;>
    simp [onModes, scalarJet, jetMat_apply', expansion, one_apply, h, zz]

lemma scalarJet_peel {f : ℂ → ℂ} {g : ℂ → Matrix U V ℂ}
    (af : AnalyticAt ℂ f 0) (ag : AnalyticAt ℂ g 0) :
    onModes U (scalarJet m f) * peel m g = peel m (fun z => f z • g z) := by
  have a : AnalyticAt ℂ (fun z => f z • (1 : Matrix U U ℂ)) 0 :=
    af.smul analyticAt_const
  rw [scalarJet_eq, ← peel_mul a ag]
  simp

lemma norm_scalarJet {f : ℂ → ℂ} (hL : 1 ≤ L) (long : d ≤ m)
    (hf : Disk 0 (3*L) (d * (3*L)) f) :
    ‖scalarJet m f‖ ≤ exp (8*L*m) := by
  have lp : 0 ≤ 3*L := by linarith
  rw [← norm_onModes (U := Unit), scalarJet_eq]
  refine (norm_jetMat (H := d * (3*L)) _ lp ?_).trans (Real.exp_le_exp.mpr ?_)
  · exact fun z hz => ⟨(hf z hz).1.smul analyticAt_const, by
      rw [norm_smul, norm_one, mul_one]; exact (hf z hz).2⟩
  · have dm : (d : ℝ) ≤ m := by exact_mod_cast long
    nlinarith

variable {H : ℝ} {F : r.T → Matrix U V ℂ} {G : r.T → Matrix V U ℂ}
  {ρ : deck r.b → Matrix U U ℂ} {P : ℕ}

section
variable [Portage]
  (rig : Rig r ρ P F G)
  (edge : Seaway Ω (r.b x) (r.b y) L)
  (hs : Shallow L s) (ht : Shallow L t)
include rig edge hs ht

lemma shift (long : d ≤ m) :
    ∃ A B : Matrix (Fin m) (Fin m) ℂ,
      ‖A‖ ≤ exp (8*L*m) ∧ ‖B‖ ≤ exp (8*L*m) ∧
      tunnel r x s d y t m F G = onModes U A * tack r x s d y t m F G ∧
      tack r x s d y t m F G = onModes U B * tunnel r x s d y t m F G := by
  let q := fun z => (slip r x y + t*z)/s
  have h z (hz : dist z 0 ≤ exp (-(3*L))) : Shallow (3*L) (q z) :=
    quotient_small edge.one edge.span hs ht hz
  let f z := q z ^ d
  have af z : AnalyticAt ℂ f z := by unfold f q; fun_prop (disch := exact hs.ne)
  have nf : f 0 ≠ 0 :=
    pow_ne_zero _ (h _ (by rw [dist_self]; positivity)).ne
  have att := spool_umbra x s d y t F G
  refine ⟨scalarJet m f⁻¹, scalarJet m f,
    norm_scalarJet edge.one long ?_, norm_scalarJet edge.one long ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨(af z).inv (pow_ne_zero _ (h _ hz).ne), ?_⟩
    change ‖((q z)^d)⁻¹‖ ≤ _
    rw [← inv_pow, norm_pow, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (h _ hz).inv.2 _
  · intro z hz
    refine ⟨af z, ?_⟩
    rw [Real.exp_nat_mul, show f z = q z ^ d from rfl, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h _ hz).2 _
  · rw [tunnel, strip_eq, ← rig.arrive,
      scalarJet_peel ((af 0).inv nf) (rig.onShore.positive ..)]
    exact peel_congr att
  · rw [tunnel, strip_eq, ← rig.arrive, scalarJet_peel (af 0)
      (rig.shadow_analytic x hs.ne d edge.span.ne t)]
    refine peel_congr ?_
    filter_upwards [att, (af 0).continuousAt.eventually_ne nf] with z hz n
    rw [hz]
    exact (smul_inv_smul₀ n _).symm

lemma fixed_scale (long : d ≤ m) (bd : Ballast r x y L H F G) :
    ‖tack r x s d y t m F G‖ ≤ exp (2*H + 20*L*m) ∧
    ‖tunnel r x s d y t m F G‖ ≤ exp (2*H + 1024*L*m) := by
  suffices h : ‖tack r x s d y t m F G‖ ≤ exp (2*H + 20*L*m) by
    refine ⟨h, ?_⟩
    obtain ⟨A,B,a,_,e,_⟩ := shift rig edge hs ht long
    rw [e]
    exact (mul_exp ((norm_onModes_le _).trans a) h).trans
      (Real.exp_le_exp.mpr (by nlinarith [edge.one]))
  have hb := Real.exp_le_exp.mpr (show L+L ≤ 3*L by linarith [edge.one])
  rw [tack, ink_spool, ink_spool]
  refine (norm_weave (H := H) d m (by linarith [edge.one]) ((edge.span.div hs).2.trans hb)
    ((ht.div hs).2.trans hb) ?_ ?_).trans (Real.exp_le_exp.mpr ?_)
  · intro z hz
    have u := room_small edge.one hs hz
    exact ⟨rig.mastG.analytic (room_mem edge.ball_left u), bd.1 _ u⟩
  · intro z hz
    have u := room_small edge.one ht hz
    exact ⟨rig.mastF.analytic (room_mem edge.ball_right u), bd.2 _ u⟩
  · have dm : (d : ℝ) ≤ m := by exact_mod_cast long
    nlinarith [edge.one]

end

public lemma translate_rate (hL : 1 ≤ L) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (hz : ‖z‖ ≤ exp L) : ‖translateMat i j z‖ ≤ exp (4*L*m) := by
  refine (norm_translateMat _ _ (by linarith) hz).trans (Real.exp_le_exp.mpr ?_)
  have ai : (i : ℝ) ≤ m := by exact_mod_cast hi
  have aj : (j : ℝ) ≤ m := by exact_mod_cast hj
  nlinarith

public lemma stretch_rate (hL : 1 ≤ L) (long : d ≤ m) (hz : ‖z‖ ≤ exp L) :
    ‖stretch d z‖ ≤ exp (4*L*m) := by
  refine (norm_stretch _ (by linarith) hz).trans (Real.exp_le_exp.mpr ?_)
  have dm : (d : ℝ) ≤ m := by exact_mod_cast long
  nlinarith

lemma estimate [Portage] {h : Helm} (rig : Rig r ρ P F G)
    (edge : Seaway Ω (r.b x) (r.b y) L) (safe : h.Safe L) (scale : |l| ≤ L)
    (bd : Ballast r x y L H F G) (long : d ≤ m) :
    Ballasted r x y L H d m F G l h := by
  have lp : 0 ≤ L*m := mul_nonneg edge.pos.le (Nat.cast_nonneg _)
  let s : ℂ := exp l
  have ss : Shallow L s := shallow_exp scale
  obtain ⟨posi,neg⟩ := fixed_scale rig edge safe.left safe.right long bd
  have tr := translate_rate edge.one long le_rfl safe.bound
  refine ⟨(fixed_scale rig edge ss ss long bd).2, ?_, posi.trans (Real.exp_le_exp.mpr
    (by linarith only [lp])), neg, ?_⟩
  · exact (mul_exp ((norm_onModes_le _).trans tr) posi).trans
      (Real.exp_le_exp.mpr (by linarith only [lp]))
  obtain ⟨_, B, _, normB, _, back⟩ := shift rig edge ss ss long
  have left := safe.left.div ss
  have right := safe.right.div ss
  have g := rig.tack_scale x s d y s m left.ne (h.t/s)
  rw [mul_div_cancel₀ _ ss.ne, mul_div_cancel₀ _ ss.ne, back] at g
  have l2 : 1 ≤ L+L := by linarith [edge.one]
  refine ⟨stretch d (h.s/s)⁻¹, translateMat d m h.z * (stretch m (h.t/s) * B),
    (stretch_rate l2 long left.inv.2).trans (Real.exp_le_exp.mpr (by linarith only [lp])),
    (mul_exp tr (mul_exp (stretch_rate l2 le_rfl right.2) normB)).trans
      (Real.exp_le_exp.mpr (by linarith only [lp])), ?_⟩
  rw [piloted, ← onModes_mul, ← onModes_mul, passageJet,
    Matrix.mul_assoc (onModes _ _), Matrix.mul_assoc (onModes _ _)
      (onModes _ B), ← g, Matrix.mul_assoc, Matrix.mul_assoc,
    (stretch_inverse _ _ left.ne).1, Matrix.mul_one]

lemma water [Portage] [Hull] (r : Roof p) : Waterline r where
  pilot F G n ne := by
    cases n
    · exact step_tack _ _ false _ _ (by simp [sizing]) F G
    · exact step_tack _ _ true _ _ ne F G
  estimate rig edge safe scale bd _ long := estimate rig edge safe scale bd long
  ballast := ballast

public theorem Leadline.of_prerequisites [Portage] [Hull] : Leadline where
  water := Lift.water
  safe n _ _ hL h := ⟨h.ne, h.safe hL n⟩
  edge := seaway_of_edges
  stable := Seaway.stable

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
