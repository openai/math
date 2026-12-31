module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Mist
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Certificate

/-!
# Transfer through smoothing

Apply a variation estimate to a fixed path with kernel offsets. The
approximants in the certificate may not converge quickly enough to pass
through difference quotients directly. Smoothing allows passing to the
limit, with bounded convergence for the transient positive-part error.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology MeasureTheory Set

open Metric
open scoped NNReal

variable {ι : Type} [Fintype ι]

namespace Mist

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : Mist F)

/-- Difference quotient in a fixed direction. -/
def dq (f : F → ℝ) (v : F) (h : ℝ) (x : F) :=
  (f (x + h • v) - f x) / h

private lemma dq_cont {f : F → ℝ} (hf : Continuous f) (v h) :
    Continuous (dq f v h) := by unfold dq; fun_prop

private lemma small_shift (v : F) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ closedBall 0 m.r, x + t • v ∈ closedBall 0 (m.r+1) := by
  have : ∀ᶠ t : ℝ in 𝓝 0, ‖t • v‖ ≤ 1 :=
    (show Continuous (fun t : ℝ => ‖t • v‖) by fun_prop).continuousAt.eventually (ge_mem_nhds (by simp))
  simp only [mem_closedBall, dist_zero_right]
  exact this.mono fun t ht x hx => (norm_add_le ..).trans (add_le_add hx ht)

/-- If approximating f within 2ε, get the smeared derivative as a
lower bound up to O(ε), regardless of dependence of approximants on h. -/
private lemma derivative_bound (f : F → ℝ) (hf : Continuous f) (v : F) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ g : F → ℝ,
      Continuous g → (∀ x ∈ closedBall 0 (m.r+1), |g x - f x| ≤ 2*ε) →
      m.d v f ≤ m.av (dq g v h) + C*ε := by
  obtain ⟨C, -, b⟩ := (m.dc v).bound
  refine ⟨2*C+1, fun ε he => ?_⟩
  have cont : Continuous (fun t : ℝ => m.d v (fun x => f (x + t • v))) :=
    m.cont_d v (by fun_prop)
  have : ∀ᶠ t : ℝ in 𝓝 0, m.d v f - ε ≤ m.d v (fun x => f (x + t • v)) :=
    cont.continuousAt.eventually (le_mem_nhds (by simpa using he))
  obtain ⟨δ,hd,hb⟩ := Metric.eventually_nhds_iff.mp (this.and (m.small_shift v))
  filter_upwards [Ioo_mem_nhdsGT hd] with h hh
  intro g hg heq
  obtain ⟨t,ht,htd⟩ := exists_hasDerivAt_eq_slope _ _ hh.1
    (fun t _ => (m.deriv hg v t).continuousAt.continuousWithinAt)
    (fun t _ => m.deriv hg v t)
  have e : m.av (dq g v h) = m.d v (fun x => g (x + t • v)) := by
    rw [htd]; unfold dq; simp [Abacus.div,Abacus.sub]
  rw [e]
  obtain ⟨h1,h2⟩ := hb (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans hh.2)
  have k := b (fun x => g (x + t • v) - f (x + t • v)) (by fun_prop)
    (2*ε) (by positivity) fun x hx => heq _ (h2 x hx)
  rw [Abacus.sub, abs_le] at k
  linarith only [h1,k.1]

private lemma integrate {b : F → ℝ} (hb : Continuous b) (v : ι → F)
    (g : ℝ → ι → F → ℝ) (K : ℝ≥0)
    (hl : ∀ᶠ h in 𝓝[>] 0, ∀ i, LipschitzWith K (g h i))
    (hp : ∀ x ∈ closedBall 0 m.r, ∀ᶠ h in 𝓝[>] 0, ∑ i, dq (g h i) (v i) h x ≤ b x)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] 0, ∑ i, m.av (dq (g h i) (v i) h) ≤ m.av b + ε := by
  let a h x := ∑ i, dq (g h i) (v i) h x
  have ca : ∀ᶠ h in 𝓝[>] 0, Continuous (a h) :=
    hl.mono fun h hh => continuous_finsetSum _ fun i _ => dq_cont (hh i).continuous ..
  let e h x := max (a h x - b x) 0
  have ce : ∀ᶠ h in 𝓝[>] 0, Continuous (e h) :=
    ca.mono fun h hh => (hh.sub hb).max continuous_const
  have ev : Tendsto (fun h => m.av (e h)) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨B,hB⟩ := m.control.compact.exists_bound_of_continuousOn hb.continuousOn
    refine m.vanish e ((∑ i, (K:ℝ) * ‖v i‖) + |B|) ?_ (fun x hx =>
      (hp x hx).mono fun h hh => max_eq_right (sub_nonpos.mpr hh))
    filter_upwards [hl,ce,self_mem_nhdsWithin] with h hh hc hpos
    change 0 < h at hpos
    refine ⟨hc, fun x hx => ?_⟩
    rw [abs_of_nonneg (show 0 ≤ e h x from le_max_right ..)]
    refine max_le (add_le_add (Finset.sum_le_sum fun i _ => ?_)
      ((neg_le_abs _).trans ((hB x hx).trans (le_abs_self _)))) (by positivity)
    rw [dq, div_le_iff₀ hpos]
    have d := (hh i).dist_le_mul (x + h • v i) x
    rw [Real.dist_eq, abs_le, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hpos] at d
    exact d.2.trans_eq (by ring)
  filter_upwards [ev.eventually (ge_mem_nhds he), ca, ce] with h heh cah ceh
  rw [← Abacus.sum]
  refine le_trans ?_ (add_le_add le_rfl heh)
  rw [← Abacus.add]
  exact m.mono cah (hb.add ceh) fun x _ => sub_le_iff_le_add'.mp (le_max_left ..)

theorem transfer (v : ι → F) {f : ι → F → ℝ} (hf : ∀ i, Continuous (f i))
    {b : F → ℝ} (hb : Continuous b)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ (g : ℝ → ι → F → ℝ) (K : ℝ≥0),
      (∀ᶠ h in 𝓝[>] 0, ∀ i, LipschitzOnWith K (g h i) (closedBall 0 (m.r+1)) ∧
        ∀ x ∈ closedBall 0 (m.r+1), |g h i x - f i x| ≤ 2*ε) ∧
      ∀ x ∈ closedBall 0 m.r, ∀ᶠ h in 𝓝[>] 0, ∑ i, dq (g h i) (v i) h x ≤ b x + ε) :
    ∑ i, m.d (v i) (f i) ≤ m.av b := by
  choose C hC using fun i => m.derivative_bound (f i) (hf i) (v i)
  have ct : Continuous (fun ε : ℝ => m.av b + ε + ε + (∑ i, C i)*ε) := by fun_prop
  suffices ∀ ε : ℝ, 0 < ε → ∑ i, m.d (v i) (f i) ≤ m.av b + ε + ε + (∑ i, C i)*ε by
    simpa using ge_of_tendsto (ct.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))) (mem_of_superset self_mem_nhdsWithin this)
  intro ε he
  obtain ⟨g,K,hl,hp'⟩ := hp ε he
  classical
  let ext h i := if H : LipschitzOnWith K (g h i) (closedBall 0 (m.r+1))
    then H.extend_real.choose else g h i
  have e : ∀ᶠ h in 𝓝[>] 0, ∀ i, LipschitzWith K (ext h i) ∧
      EqOn (g h i) (ext h i) (closedBall 0 (m.r+1)) := by
    filter_upwards [hl] with h hh
    intro i; unfold ext; rw [dite_eq_left (hh i).1]
    exact (hh i).1.extend_real.choose_spec
  have ep (x) (hx : x ∈ closedBall 0 m.r) :
      ∀ᶠ h in 𝓝[>] 0, ∑ i, dq (ext h i) (v i) h x ≤ b x + ε := by
    have s := eventually_all.mpr fun i => m.small_shift (v i)
    filter_upwards [e,hp' x hx,s.filter_mono nhdsWithin_le_nhds] with h hh hj hs
    refine (Finset.sum_congr rfl (fun i _ => ?_)).le.trans hj
    rw [dq,dq,(hh i).2 (closedBall_subset_closedBall (by linarith : m.r ≤ m.r+1) hx),
      (hh i).2 (hs i x hx)]
  obtain ⟨h,sum,hext,hl',dh⟩ := ((m.integrate (b := fun x => b x + ε) (hb.add continuous_const)
    v ext K (e.mono fun _ h i => (h i).1) ep ε he).and
      (e.and (hl.and (eventually_all.mpr fun i => hC i ε he)))).exists
  rw [Abacus.add,m.const] at sum
  refine le_trans ?_ (add_le_add sum le_rfl)
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => dh i _ (hext i).1.continuous fun x hx => by
    rw [← (hext i).2 hx]; exact (hl' i).2 x hx

end Mist

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : E → Price n → ℝ} {D e : E → ℝ} {y : Fin n → ℝ} {c : Fin n → ℝ → ℝ} {B : ℝ}
  {P : E → Price n → Price n → Fin n → ℝ → ℝ}

theorem Certificate.cont (cert : Certificate W D e y c B P)
    {X : Type*} [TopologicalSpace X] {x : X → E} {p : X → Price n}
    (hx : Continuous x) (hp : Continuous p) (h : ∀ z, Monotone (p z)) :
    Continuous (fun z => W (x z) (p z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨R,hR,hxR,hpR⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((eventually_gt_atTop ‖x z‖).and (eventually_gt_atTop ‖p z‖))).exists
  obtain ⟨U,sc⟩ := cert R hR (ε/3) (by positivity)
  obtain ⟨K,k⟩ := sc.lip
  obtain ⟨t,kl,ka⟩ := (k.and sc.approx).exists
  have d : Continuous (fun w => K * (‖x w - x z‖ + ‖p w - p z‖)) := by fun_prop
  filter_upwards [hx.norm.continuousAt.eventually (ge_mem_nhds hxR),
    hp.norm.continuousAt.eventually (ge_mem_nhds hpR),
    (d.continuousAt (x := z)).eventually
      (gt_mem_nhds (a := ε/3) (by simpa using he))] with w hw hq hd
  have bw : Box R (p w) := ⟨h _, hq⟩
  have bz : Box R (p z) := ⟨h _, hpR.le⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [abs_le.mp (ka _ _ hw bw), abs_le.mp (ka _ _ hxR.le bz),
    abs_lt.mp ((kl _ _ _ _ hw hxR.le bw bz).trans_lt hd)]

structure Route (s t : Price n) (p q : ι → Price n) (j : ι → Fin n) (l : ι → ℝ) : Prop where
  start : Monotone s
  finish : Monotone t
  before (a) : Monotone (p a)
  after (a) : Monotone (q a)
  pos (a) : 0 < l a
  step (a i) : p a i = q a i + if i = j a then l a else 0
  telescope (f : Price n → ℝ) : (∑ a, (f (q a) - f (p a))) = f t - f s

lemma mono_shift {p : Price n} (h : Monotone p) (z) : Monotone (shift p z) :=
  fun _ _ hij => add_le_add (h hij) le_rfl

lemma cont_shift (p : Price n) : Continuous (shift p) :=
  continuous_pi fun _ => continuous_const.add continuous_id

variable {s t : Price n} {p q : ι → Price n} {j : ι → Fin n} {l : ι → ℝ}

private lemma Route.paths (route : Route s t p q j l) (K : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ z ∈ closedBall 0 K,
      Path (R-1) (shift s z) (shift t z) (fun a => shift (p a) z)
        (fun a => shift (q a) z) j l := by
  have h {p : Price n} (hp : Monotone p) :
      ∀ᶠ R in atTop, ∀ z ∈ closedBall 0 K, Box (R-1) (shift p z) := by
    obtain ⟨b,hb⟩ := (isCompact_closedBall 0 K).exists_bound_of_continuousOn (cont_shift p).continuousOn
    filter_upwards [eventually_ge_atTop (b+1)] with R hR z hz
    exact ⟨mono_shift hp z, (hb z hz).trans (by linarith)⟩
  filter_upwards [h route.start,h route.finish,
    eventually_all.mpr (fun a => h (route.before a)),
    eventually_all.mpr (fun a => h (route.after a))] with R hs ht hp hq z hz
  refine ⟨hs _ hz,ht _ hz,fun a => hp a _ hz,fun a => hq a _ hz,route.pos,
    fun a i => ?_, fun f => route.telescope (fun p => f (shift p z))⟩
  rw [shift,route.step,shift,add_right_comm]

omit [NormedSpace ℝ E] in
lemma pair_fst (z : E × ℝ) : ‖z.1‖ ≤ ‖z‖ := le_max_left ..

omit [NormedSpace ℝ E] in
lemma pair_snd (z : E × ℝ) {δ : ℝ} (hd : |δ| ≤ 1) : |δ*z.2| ≤ ‖z‖ := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans (le_max_right ‖z.1‖ ‖z.2‖)

/-- Difference at a kernel offset. -/
def diff (x : E) (δ : ℝ) (U : E → Price n → ℝ) (p q : Price n) (z : E × ℝ) :=
  U (x+z.1) (shift q (δ*z.2)) - U (x+z.1) (shift p (δ*z.2))

private lemma diff_cov (x : E) {δ : ℝ} (hd : δ ≠ 0)
    (U : E → Price n → ℝ) (p q : Price n) (z : E × ℝ) (h : ℝ) (v : E) (d : ℝ) :
    diff x δ U p q (z + h • (v,d/δ)) =
      U (x+z.1+h • v) (shift (shift q (δ*z.2)) (h*d)) -
        U (x+z.1+h • v) (shift (shift p (δ*z.2)) (h*d)) := by
  have e (p : Price n) : shift p (δ*(z + h • (v,d/δ)).2) =
      shift (shift p (δ*z.2)) (h*d) := by
    ext i
    simp only [shift, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring
  rw [diff,e,e,add_assoc]
  rfl

omit [NormedSpace ℝ E] in
private lemma pull_lip (x : E) {δ : ℝ} (hd : |δ| ≤ 1) (U : E → Price n → ℝ)
    {S : Set (E × ℝ)} {K : ℝ} (p : Price n)
    (hl : ∀ z ∈ S, ∀ w ∈ S, |U (x+z.1) (shift p (δ*z.2)) - U (x+w.1) (shift p (δ*w.2))|
      ≤ K * (‖(x+z.1)-(x+w.1)‖ + ‖shift p (δ*z.2) - shift p (δ*w.2)‖)) :
    LipschitzOnWith ⟨2*|K|,by positivity⟩ (fun z => U (x+z.1) (shift p (δ*z.2))) S := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
  rw [Real.dist_eq, dist_eq_norm]
  change _ ≤ 2*|K| * ‖z-w‖
  refine (hl z hz w hw).trans ?_
  rw [add_sub_add_left_eq_sub, show 2*|K| * ‖z-w‖ = |K| * (‖z-w‖+‖z-w‖) by ring]
  refine mul_le_mul (le_abs_self _) (add_le_add (pair_fst (z-w)) ?_)
    (by positivity) (abs_nonneg _)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Pi.sub_apply, shift, shift, add_sub_add_left_eq_sub, ← mul_sub]
  exact pair_snd (z-w) hd

theorem Certificate.smooth (cert : Certificate W D e y c B P) (he : Continuous e)
    (route : Route s t p q j l)
    (m : Mist (E × ℝ)) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1)
    (x : E) (v : ι → E) (r : ι → ℝ)
    (hi : ∀ z ∈ closedBall (0:E × ℝ) m.r, ∀ i, B * ‖x+z.1‖^2+1 ≤ shift s (δ*z.2) i)
    (lo : ∀ z ∈ closedBall (0:E × ℝ) m.r, ∀ i, shift t (δ*z.2) i ≤ -(B * ‖x+z.1‖^2+1))
    (cp : ∀ a, Continuous (fun z : E × ℝ => P (x+z.1) (shift (p a) (δ*z.2)) (shift (q a) (δ*z.2))
      (j a) (l a))) :
    m.av (fun z => e (x+z.1) - ∑ i, shift t (δ*z.2) i * y i) ≤
      ∑ a, (m.av (fun z => r a * diff x δ W (p a) (q a) z + l a*c (j a) (r a) -
          P (x+z.1) (shift (p a) (δ*z.2)) (shift (q a) (δ*z.2)) (j a) (l a)) -
        m.d (v a, D (v a)/δ) (diff x δ W (p a) (q a))) := by
  have cf (a) : Continuous (diff x δ W (p a) (q a)) := by
    have h {p : Price n} (hp : Monotone p) :
        Continuous (fun z : E × ℝ => W (x+z.1) (shift p (δ*z.2))) :=
      cert.cont (by fun_prop) ((cont_shift _).comp (by fun_prop)) fun _ => mono_shift hp _
    exact (h (route.after a)).sub (h (route.before a))
  rw [Finset.sum_sub_distrib, le_sub_comm, ← Abacus.sum, ← Abacus.sub]
  refine m.transfer _ cf ?_ ?_
  · have ct (i) : Continuous (fun z : E × ℝ => shift t (δ*z.2) i) := by unfold shift; fun_prop
    apply Continuous.sub
    · apply continuous_finsetSum
      intro a _
      exact (((cf a).const_mul _).add continuous_const).sub (cp a)
    · apply Continuous.sub
      · fun_prop
      · apply continuous_finsetSum
        intro i _
        exact (ct i).mul continuous_const
  intro ε hε
  have hd' : |δ| ≤ 1 := (abs_of_pos hd).trans_le hd1
  obtain ⟨R,hR,hx,hf,paths,hv,hr,hl⟩ :=
    ((eventually_gt_atTop (1:ℝ)).and <|
      (eventually_ge_atTop (‖x‖+m.r+2)).and <|
      (eventually_ge_atTop (Fintype.card ι : ℝ)).and <|
      (route.paths (m.r+1)).and <|
      (eventually_all.mpr fun a => eventually_ge_atTop ‖v a‖).and <|
      (eventually_all.mpr fun a => eventually_ge_atTop |r a|).and
      (eventually_all.mpr fun a => eventually_ge_atTop (1/l a))).exists
  have px (z : E × ℝ) (hz : z ∈ closedBall 0 (m.r+1)) : ‖x+z.1‖ ≤ R-1 := by
    simp at hz
    linarith [norm_add_le x z.1, pair_fst z]
  have shiftok (z : E × ℝ) (hz : z ∈ closedBall 0 (m.r+1)) : δ*z.2 ∈ closedBall 0 (m.r+1) := by
    simp at hz ⊢
    rw [← abs_mul]
    exact (pair_snd z hd').trans hz
  obtain ⟨U,sc⟩ := cert R hR ε hε
  obtain ⟨K,hK⟩ := sc.lip
  let N : ℝ≥0 := ⟨2*|K|,by positivity⟩
  refine ⟨fun h a => diff x δ (U h) (p a) (q a), N+N, ?_, ?_⟩
  · filter_upwards [hK,sc.approx] with h kl ka
    intro a
    have hR' : R-1 ≤ R := by linarith
    have ok {b : Price n} (h : Box (R-1) b) : Box R b := ⟨h.1,h.2.trans hR'⟩
    have pz z hz := ok ((paths _ (shiftok z hz)).before a)
    have qz z hz := ok ((paths _ (shiftok z hz)).after a)
    have xz z hz := (px z hz).trans hR'
    constructor
    · exact (pull_lip x hd' (U h) (q a) fun z hz w hw =>
        kl _ _ _ _ (xz z hz) (xz w hw) (qz z hz) (qz w hw)).sub
        (pull_lip x hd' (U h) (p a) fun z hz w hw =>
        kl _ _ _ _ (xz z hz) (xz w hw) (pz z hz) (pz w hw))
    · intro z hz
      rw [diff,diff,sub_sub_sub_comm,two_mul]
      exact (abs_sub ..).trans (add_le_add (ka _ _ (xz z hz) (qz z hz))
        (ka _ _ (xz z hz) (pz z hz)))
  · intro z hz
    have hz' : z ∈ closedBall 0 (m.r+1) := closedBall_subset_closedBall (by linarith) hz
    filter_upwards [sc.inequality (paths _ (shiftok z hz')) _ v r (px z hz') (hi z hz)
      (lo z hz) hv hr hf (fun a =>
      (div_le_comm₀ (by linarith) (route.pos a)).mpr (hl a))] with h hi
    simp only [Mist.dq,diff_cov x hd.ne']
    rw [sub_add_eq_add_sub, add_comm _ ε, le_sub_iff_add_le']
    exact hi
