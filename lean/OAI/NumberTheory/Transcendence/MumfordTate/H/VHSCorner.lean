module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSAction
import OAI.NumberTheory.Transcendence.Shared.AnalyticTangent
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV

/-!
# Isolation at a punctured polydisc corner

A sufficiently deep incidence point serves as an anchor. Pass to the log cover;
there is a horizontal period branch through the anchor, staying close along
bounded imaginary translates (disc principle). Thus local monodromy acts
through a finite stabilizer; a Kummer pullback gives a single-valued lift.
On the real torus through the anchor the lift stays in a trap; thus also inside.
Hence bounded holomorphic coordinates extend across punctures (for simplicity
we multiply by a monomial). Further incidence points with period immersion
are thus regular zeros of analytic functions at the corner, so can't accumulate.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {M : Model V}

namespace Corner

open Complex Function Metric

variable {ι : Type*} [Fintype ι]
local notation "E" => ι → ℂ

variable {x z : ι → ℂ} {n : ℕ}

def Punct (x : E) : Prop := ∀ i, x i ≠ 0

omit [Fintype ι] in
theorem Punct.pow (hx : Punct x) (n : ℕ) : Punct (x^n) := by
  intro i; rw [Pi.pow_apply]; exact pow_ne_zero _ (hx i)

theorem injective_fderiv_pow (hx : Punct x) (hn : 0 < n) :
    Injective (fderiv ℂ (· ^ n) x) := by
  rw [injective_iff_map_eq_zero, fderiv_fun_pow _ (f := fun a => a) differentiableAt_id]
  intro v hv
  ext i
  simpa [hx i, hn.ne'] using congrFun hv i

theorem freq_pow (hn : 0 < n) {p : (E) → Prop} (hp : ∃ᶠ x in 𝓝 0, Punct x ∧ p x) :
    ∃ᶠ x in 𝓝 0, Punct x ∧ p (x^n) := by
  intro h
  obtain ⟨ε, he, h⟩ := eventually_nhds_iff_ball.mp h
  obtain ⟨y,⟨hy, hp⟩, hy'⟩ := (hp.and_eventually (eventually_mem_set.mpr
    (ball_mem_nhds 0 (pow_pos he n)))).exists
  let x (i : ι) := exp (log (y i) / n)
  have e (i) : x i ^ n = y i := by
    rw [show x _ = _ from rfl, ← exp_nat_mul, mul_div_cancel₀ _ (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne'), exp_log (hy i)]
  refine h x ?_ ⟨fun _ => exp_ne_zero _, by rw [show x ^ n = y by ext i; exact (Pi.pow_apply ..).trans (e i)]; exact hp⟩
  rw [mem_ball_zero_iff, pi_norm_lt_iff he]
  intro i
  apply lt_of_pow_lt_pow_left₀ _ he.le
  rw [← norm_pow, e]
  exact (norm_le_pi_norm y i).trans_lt (mem_ball_zero_iff.mp hy')

/-! ## Logarithmic chart and local logs -/

variable {r : ℝ}

def D (r : ℝ) : Set (E) := ball 0 r ∩ {x | Punct x}
def U (r : ℝ) : Set (E) := {z | ∀ i, (z i).re < Real.log r}

theorem openD : IsOpen (D (ι := ι) r) := by
  unfold D Punct
  rw [Set.ofPred_forall]
  exact isOpen_ball.inter (isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const)

theorem openU : IsOpen (U (ι := ι) r) := by
  unfold U
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_re.comp (continuous_apply i)) continuous_const

omit [Fintype ι] in
theorem convexU : Convex ℝ (U (ι := ι) r) := by
  unfold U
  rw [Set.ofPred_forall]
  exact convex_iInter fun i =>
    convex_halfSpace_lt (reCLM.comp (ContinuousLinearMap.proj i : (E) →L[ℝ] ℂ)).isLinear _

def e (z : E) : E := fun i => exp (z i)
def l (x : E) : E := fun i => log (x i)

omit [Fintype ι] in
theorem el (hx : Punct x) : e (l x) = x := funext fun i => exp_log (hx i)

theorem memU (hr : 0 < r) : z ∈ U r ↔ e z ∈ D r := by
  simp [U, D, e, Punct, pi_norm_lt_iff hr, norm_exp, ← Real.lt_log_iff_exp_lt hr]

theorem memU_l (hr : 0 < r) (hx : x ∈ D r) : l x ∈ U r := (memU hr).mpr (by rwa [el hx.2])

theorem coord_a (i : ι) : AnalyticAt ℂ (fun x => x i) x :=
  (ContinuousLinearMap.proj i : (E) →L[ℂ] ℂ).analyticAt _

theorem ae : AnalyticAt ℂ e z :=
  analyticAt_pi_iff.mpr fun i => (coord_a i).cexp

theorem deep (hr : 0 < r) (R : ℝ) :
    ∀ᶠ x : (E) in 𝓝 0, Punct x → x ∈ D r ∧ closedBall (l x) R ⊆ U r := by
  filter_upwards [ball_mem_nhds 0 hr,
    ball_mem_nhds 0 (Real.exp_pos (Real.log r - R))] with x hx hx' hn
  refine ⟨⟨hx, hn⟩, fun z hz i => ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hz
  have h : (z i).re - Real.log ‖x i‖ ≤ R :=
    by simpa [l, log_re] using (re_le_norm _).trans ((norm_le_pi_norm (z - l x) i).trans hz)
  have g := (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr (hn i))).mpr
    ((norm_le_pi_norm x i).trans_lt (mem_ball_zero_iff.mp hx'))
  linarith

omit [Fintype ι] in
theorem im_l (x : E) (i : ι) : |(l x i).im| < 5 :=
  by simpa [l, log_im] using (abs_arg_le_pi (x i)).trans_lt (Real.pi_le_four.trans_lt (by norm_num : (4:ℝ) < 5))

theorem sector {z : E} (hm : ∀ i, ‖e z i‖ = ‖x i‖)
    (hz : ∀ i, |(z i).im| < 5) : ‖z - l x‖ ≤ 10 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  have he := congrArg Real.log (hm i)
  rw [e, norm_exp, Real.log_exp, ← log_re] at he
  refine (norm_le_abs_re_add_abs_im (z i - l x i)).trans ?_
  rw [sub_re, sub_im, show (z i).re = (l x i).re from he, sub_self, abs_zero, zero_add]
  exact (abs_sub _ _).trans (by linarith [hz i, im_l x i])

theorem local_log (hr : 0 < r) (hx : x ∈ D r) :
    ∃ g, AnalyticAt ℂ g x ∧ g x ∈ U r ∧
      ∀ᶠ y in 𝓝 x, e (g y) = e (l y) ∧ ‖g y - l y‖ ≤ 10 := by
  let g (y : E) (i : ι) := l x i + log (y i / x i)
  have hn : Punct x := hx.2
  have a (i) : AnalyticAt ℂ (fun y => g y i) x :=
    analyticAt_const.add (((coord_a i).div analyticAt_const (hn i)).clog (by simp [hn i]))
  have eq : g x = l x := funext fun i => by simp [g, hn i]
  refine ⟨g, analyticAt_pi_iff.mpr a, by rw [eq]; exact memU_l hr hx, ?_⟩
  have h : ∀ᶠ y in 𝓝 x, ∀ i, |(g y i).im| < 5 := eventually_all.mpr fun i =>
    ((continuous_im.continuousAt.comp (a i).continuousAt).abs).eventually
      (gt_mem_nhds (show |(g x i).im| < 5 by rw [eq]; exact im_l ..))
  filter_upwards [h, openD.mem_nhds hx] with y hy hy'
  have eg : e (g y) = y := by
    funext i
    unfold e g
    rw [ l, exp_add, exp_log (hn i), exp_log (div_ne_zero (hy'.2 i) (hn i)),
      mul_div_cancel₀ _ (hn i)]
  exact ⟨eg.trans (el hy'.2).symm, sector (by rw [eg]; intros; rfl) hy⟩

variable {B : Flag M} {obs : (ι → ℂ) → Set (Fil V)} {F : (ι → ℂ) → Flag M}

theorem invariant (hn : 0 < n) (he : ∀ g : M.group, g • B = B → g ^ n = 1)
    (hf : ∀ z ∈ U r, Branch (fun z => obs (e z ^ n)) F z)
    (hx : x ∈ U r) (hb : F x = B)
    (hnear : ∀ y, dist y x ≤ 10 → (F y).obs = B.obs → F y = B)
    (hz : z ∈ U r) {z' : E} (heq : e z' = e z) (hzz : ‖z' - z‖ ≤ 10) :
    F z' = F z := by
  let w := (n:ℂ)⁻¹ • (z' - z)
  have n0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hw : n • w = z' - z := by
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    exact smul_inv_smul₀ n0 _
  have eqy (y : E) : e (y+w) ^ n = e y ^ n := by
    ext i
    have hwi : n * w i = z' i - z i := by simpa using congrFun hw i
    have ei : exp (z' i) = exp (z i) := congrFun heq i
    rw [Pi.pow_apply, Pi.pow_apply, e, e, Pi.add_apply, exp_add, mul_pow, ← exp_nat_mul (w i),
      hwi, exp_sub, ei, div_self (exp_ne_zero _), mul_one]
  have hyw {y : E} (hy : y ∈ U r) : y + w ∈ U r := by
    intro i
    have hi := congrArg (fun x => Real.log ‖x‖) (congrFun (eqy y) i)
    simp only [Pi.pow_apply, e, norm_pow, norm_exp, Real.log_pow, Real.log_exp] at hi
    rw [mul_left_cancel₀ (by exact_mod_cast hn.ne') hi]
    exact hy i
  obtain ⟨g, hg⟩ := related (G := fun y => F (y+w)) (fun y hy => (hf y hy).1)
    (fun y hy => Horizontal.comp (φ := fun y => y+w) (hf _ (hyw hy)).1
      (analyticAt_id.add analyticAt_const))
    convexU.isPreconnected
    (fun y hy => by rw [← (hf y hy).2, ← (hf _ (hyw hy)).2]; exact congrArg obs (eqy y).symm)
    (by rw [openU.interior_eq]; exact ⟨x,hx⟩)
  subst B
  have hgx : g • F x = F x := by
    have eg : g • F x = F (x+w) := hg hx
    rw [eg]
    refine hnear _ ?_ (by rw [← eg, Flag.obs_smul])
    rw [dist_eq_norm, add_sub_cancel_left]
    rw [show w = _ from rfl, norm_smul, norm_inv, Complex.norm_natCast]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast hn))).trans hzz
  have hit (k : ℕ) : z + k • w ∈ U r ∧ g^k • F z = F (z + k • w) := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc, pow_succ', mul_smul, ih.2]
      exact ⟨hyw ih.1, hg ih.1⟩
  simpa [hw, he _ hgx] using (hit n).2.symm

variable {K : Set (Flag M)}

omit [FiniteDimensional ℂ V] in
theorem trap_vertex (hr : 0 < r) (hk : Flag.Trap K) (hx : x ∈ D r)
    (hf : ∀ y ∈ D r, HAt F y)
    (h : ∀ y : E, (∀ i, ‖y i‖ = ‖x i‖) → F y ∈ K) :
    ∀ᶠ y in 𝓝 0, Punct y → F y ∈ K := by
  classical
  have xp (i) := norm_pos_iff.mpr (hx.2 i)
  have shrink : ∀ᶠ y : E in 𝓝 0, ∀ i, ‖y i‖ ≤ ‖x i‖ := eventually_all.mpr fun i =>
    (continuous_apply i).norm.continuousAt.eventually
      (ge_mem_nhds (by simpa using xp i))
  have inD {y : E} (hy : ∀ i, ‖y i‖ ≤ ‖x i‖) (pn : Punct y) : y ∈ D r :=
    ⟨mem_ball_zero_iff.mpr ((pi_norm_lt_iff hr).mpr fun i =>
      (hy i).trans_lt ((pi_norm_lt_iff hr).mp (mem_ball_zero_iff.mp hx.1) i)), pn⟩
  suffices fill : ∀ (S : Finset ι) (y : E), (∀ i, ‖y i‖ ≤ ‖x i‖) → Punct y →
      (∀ i ∉ S, ‖y i‖ = ‖x i‖) → F y ∈ K by
    exact shrink.mono fun y hy pn => fill Finset.univ y hy pn (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun y _ _ he => h y (by simpa using he)
  | @insert i S hi ih =>
    intro y hy pn he
    let p := fun t => update y i t
    have hp t : AnalyticAt ℂ p t := by
      refine analyticAt_pi_iff.mpr fun j => ?_
      rcases eq_or_ne j i with rfl|jne
      · simpa using! (analyticAt_id (𝕜 := ℂ) (z := t))
      · simp only [update_of_ne jne]
        exact analyticAt_const
    have p₁ {t} (ht : ‖t‖ ≤ ‖x i‖) (j) : ‖p t j‖ ≤ ‖x j‖ := by
      rcases eq_or_ne j i with rfl|jne
      · simpa [p]
      · simpa [p, jne] using hy j
    have p₂ {t} (ht : t ≠ 0) : Punct (p t) := by
      intro j
      rcases eq_or_ne j i with rfl|jne
      · simpa [p]
      · simpa [p, jne] using pn j
    rw [← show p (y i) = y by simp [p]]
    refine hk _ (F ∘ p) (fun t h₁ h₂ =>
      Horizontal.comp (φ := p) (f := fun y => (F y).fil) (hf _ (inD (p₁ h₂) (p₂ h₁))) (hp t)) ?_ _ (pn i) (hy i)
    intro t ht
    refine ih _ (p₁ ht.le) (p₂ (norm_pos_iff.mp (ht.symm ▸ xp i))) (fun j hj => ?_)
    rcases eq_or_ne j i with rfl|jne
    · simpa [p]
    · simpa [p, jne] using he j (by simp [jne, hj])

/-- From visible points approaching the corner to a trapped branch. -/
theorem trapped (hr : 0 < r)
    (hn : 0 < n) (he : ∀ g : M.group, g • B = B → g ^ n = 1)
    {a : (ι → ℂ) → Prop}
    (hv : ∀ x ∈ D r, M.VarAt (fun y => obs (y^n)) x (a x))
    (freq : ∃ᶠ x in 𝓝 0, Punct x ∧ B.fil ∈ obs (x^n))
    (hk : Flag.Trap K) (kn : K ∈ 𝓝 B) :
    ∃ F : (E) → Flag M,
      (∀ x ∈ D r, Branch (fun y => obs (y^n)) F x) ∧
      ∀ᶠ x in 𝓝 0, Punct x → F x ∈ K := by
  obtain ⟨δ,hδ,rad⟩ := Flag.radius (E) (inter_mem kn B.eventually_isolated)
  obtain ⟨x,⟨hx,hb⟩,hx'⟩ := (freq.and_eventually (deep hr (10 / δ))).exists
  obtain ⟨xd,xd'⟩ := hx' hx
  have xu := memU_l hr xd
  have vz (z) (hz : z ∈ U r) : M.VarAt (fun z => obs (e z ^ n)) z False := by
    rcases hv (e z) ((memU hr).mp hz) with h|⟨f,hf,_⟩
    · exact Or.inl (ae.continuousAt.eventually h)
    · exact Or.inr ⟨f ∘ e, (ae.continuousAt.eventually hf).mono
        (fun _ h => ⟨h.1,h.2.1.comp ae,h.2.2⟩), False.elim⟩
  obtain ⟨F,hF0,hF⟩ := Model.lift_convex openU convexU (a := fun _ => False)
    vz xu (β := B.fil) (by simpa [el hx])
  have hB := Flag.ext hF0
  have small := rad F (l x) (10/δ) hB (fun y hy => (hF _ (xd' hy)).1.lineAt)
  rw [div_mul_cancel₀ _ hδ.ne'] at small
  have horiz (y : E) (hy : y ∈ D r) : HAt (F ∘ l) y := by
    obtain ⟨g,hg,hgu,h⟩ := local_log hr hy
    have C : HAt (F ∘ g) y :=
      (hF _ hgu).1.comp (φ := g) hg
    apply C.congr
    filter_upwards [h, openD.mem_nhds hy] with t ht td
    exact congrArg Flag.fil (invariant hn he hF xu hB (fun y hy => (small y hy).2)
      (memU_l hr td) ht.1 ht.2)
  refine ⟨F ∘ l, (fun y hy => ⟨horiz y hy, ?_⟩), trap_vertex hr hk xd horiz ?_⟩
  · simpa [el hy.2] using (hF _ (memU_l hr hy)).2
  · intro y hy
    have pn : Punct y := fun i => norm_pos_iff.mp (by rw [hy]; exact norm_pos_iff.mpr (hx i))
    exact (small _ (by rw [dist_eq_norm]; exact sector (by rwa [el pn]) (im_l y))).1

open Asymptotics

theorem isolated_bounded {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [FiniteDimensional ℂ Y]
    {o : X} {a : X → ℂ} (ha : AnalyticAt ℂ a o) {c : ℝ} {f : X → Y}
    (h : ∀ᶠ x in 𝓝 o, a x ≠ 0 → DifferentiableAt ℂ f x ∧ ‖f x‖ ≤ c) :
    ∀ᶠ x in 𝓝 o, a x ≠ 0 → f x = 0 → Injective (fderiv ℂ f x) → x = o := by
  have := FiniteDimensional.complete ℂ Y
  let g x := (a x * a x) • f x
  have hg : AnalyticAt ℂ g o := by
    apply Analytic.analyticAt_iff.mpr
    filter_upwards [ha.eventually_analyticAt, eventually_eventually_nhds.mpr h] with x hx hh
    by_cases hz : a x = 0
    swap
    · exact (hx.mul hx).differentiableAt.smul (hh.self_of_nhds hz).1
    refine ⟨0, .of_isLittleO ?_⟩
    simp only [g, hz, zero_mul, zero_smul, zero_apply, sub_zero]
    have d := hx.differentiableAt.hasFDerivAt
    have da : (fun y => a y * a y) =o[𝓝 x] (fun y => y - x) := by
      simpa [hz] using (d.mul d).isLittleO
    refine IsBigO.trans_isLittleO ?_ da
    refine .of_bound c ?_
    filter_upwards [hh] with y hy
    by_cases z : a y = 0
    · simp [z]
    rw [norm_smul, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hy z).2 (norm_nonneg _)
  filter_upwards [AnalyticTangent.regular_isolated_complex hg, h, ha.eventually_analyticAt]
    with x hx hh ax hn hz hi
  apply hx (by simp [g, hz])
  unfold g
  rw [fderiv_fun_smul (c := fun x => a x * a x) (ax.mul ax).differentiableAt (hh hn).1, hz]
  simpa using! (smul_right_injective Y (mul_ne_zero hn hn)).comp hi

theorem isolationP {a : (E) → Prop}
    (hv : ∀ᶠ x in 𝓝 0, Punct x → M.VarAt obs x (a x)) (β : Fil V) :
    ∀ᶠ x in 𝓝 0, Punct x → a x → β ∈ obs x → x = 0 := by
  by_contra! freq
  obtain ⟨x,⟨hx, _, hb, _⟩, hx'⟩ := (freq.and_eventually hv).exists
  have pos : M.Positive β := by
    rcases Model.varAt_iff.mp (hx' hx) with hz | ⟨G,hg,_⟩
    · rw [hz.self_of_nhds] at hb
      exact hb.elim
    rw [hg.self_of_nhds.2] at hb
    exact Flag.positive_of_mem_obs hb
  let B : Flag M := ⟨β,pos⟩
  obtain ⟨n,hn,he⟩ := B.finite_exponent
  let Obs (y : E) := obs (y^n)
  have hv' : ∀ᶠ x in 𝓝 0, Punct x → M.VarAt Obs x (a (x^n)) := by
    have t : Tendsto (fun x : E => x^n) (𝓝 0) (𝓝 0) := by
      simpa [hn.ne'] using (tendsto_id (x := 𝓝 (0 : E))).pow n
    filter_upwards [t.eventually hv] with y hy hn'
    exact (hy (hn'.pow n)).comp (p := (· ^ n)) (analyticAt_id.pow n) (injective_fderiv_pow hn' hn)
  obtain ⟨r,hr,h⟩ := eventually_nhds_iff_ball.mp hv'
  obtain ⟨K,kn,kc,ks,kt⟩ := Flag.exists_trap (inter_mem B.hood_mem_nhds B.eventually_isolated)
  have fr := freq_pow hn freq
  obtain ⟨F,hF,hK⟩ := trapped (obs := obs) (a := fun y => a (y^n))
    hr hn he (fun y hy => h y hy.1 hy.2)
    (fr.mono fun y hy => ⟨hy.1, hy.2.2.1⟩) kt kn
  let f (y : E) := B.chart (F y) - B.chart B
  obtain ⟨c,hc⟩ := kc.bddAbove_image
    (((B.continuousOn_chart.mono (ks.trans Set.inter_subset_left)).sub
      (continuousOn_const (c := B.chart B))).norm)
  let p (y : E) := ∏ i, y i
  have ap : AnalyticAt ℂ p 0 := Finset.analyticAt_fun_prod _ (f := fun i (y : E) => y i)
    fun i _ => coord_a i
  have pn (y) : p y ≠ 0 ↔ Punct y := by simp [p, Finset.prod_eq_zero_iff, Punct]
  have aux : ∀ᶠ y in 𝓝 0, p y ≠ 0 → DifferentiableAt ℂ f y ∧ ‖f y‖ ≤ c := by
    filter_upwards [ball_mem_nhds 0 hr, hK] with y hy hy' hp
    have u := (pn y).mp hp
    exact ⟨((hF y ⟨hy,u⟩).1.analyticAt_chart (ks (hy' u)).1).differentiableAt.sub_const _,
      hc (Set.mem_image_of_mem _ (hy' u))⟩
  apply fr
  filter_upwards [isolated_bounded ap aux, ball_mem_nhds 0 hr, hK] with y iso hy hy' hy''
  obtain ⟨u,ay,by',ne⟩ := hy''
  have d : y ∈ D r := ⟨hy,u⟩
  obtain ⟨kh,ki⟩ := ks (hy' u)
  have eq : F y = B := by
    obtain ⟨g,hg⟩ := Flag.of_mem_obs (G := B) (F := F y) (by rw [← (hF _ d).2]; exact by')
    exact ki (by rw [← hg, Flag.obs_smul])
  have kz : ker F y = ⊥ := (h y hy u).ker_eq_bot ay (eventually_of_mem (openD.mem_nhds d) hF)
  suffices y = 0 by simp [this, hn.ne'] at ne
  refine iso ((pn y).mpr u) (by simp [f, eq]) ?_
  unfold f
  rw [fderiv_sub_const, injective_iff_map_eq_zero]
  intro v hv
  have : v ∈ ker F y := ((hF y d).1.invisible_iff kh _).mpr hv
  simpa [kz] using this

open ContinuousLinearMap

/-- Isolation criterion on a polydisc complementing a coordinate divisor. -/
public theorem isolation (s : Set ι) {a : (E) → Prop}
    (hv : ∀ᶠ x in 𝓝 0, (∀ i ∈ s, x i ≠ 0) → M.VarAt obs x (a x)) (β : Fil V) :
    ∀ᶠ x in 𝓝 0, (∀ i ∈ s, x i ≠ 0) → a x → β ∈ obs x → x = 0 := by
  classical
  have aux (t : Set ι) (ht : s ⊆ t) :
      ∀ᶠ x in 𝓝 0, (∀ i, x i ≠ 0 ↔ i ∈ t) → a x → β ∈ obs x → x = 0 := by
    let p : (t → ℂ) →L[ℂ] (E) := pi fun i => if h : i ∈ t then proj ⟨i,h⟩ else 0
    let q : (E) →L[ℂ] (t → ℂ) := pi fun i => proj i.val
    have left : LeftInverse q p := by intro y; ext i; simp [p, q]
    have hp : ∀ᶠ y in 𝓝 0, Punct y → M.VarAt (obs ∘ p) y (a (p y)) := by
      filter_upwards [(show Tendsto p (𝓝 0) (𝓝 0) by simpa using p.continuous.tendsto 0).eventually hv]
        with y hy pn
      exact (hy (fun i hi => by simpa [p, ht hi] using pn ⟨_,ht hi⟩)).comp
        (p.analyticAt _) (by rw [p.fderiv]; exact left.injective)
    have tq : Tendsto q (𝓝 0) (𝓝 0) := by simpa using q.continuous.tendsto 0
    filter_upwards [tq.eventually (isolationP (a := a ∘ p) hp β)] with x iso hx
    have e : p (q x) = x := by
      ext i
      by_cases hi : i ∈ t
      · simp [p, q, hi]
      · have z := not_ne_iff.mp ((hx i).not.mpr hi)
        simp [p, hi, z]
    rw [← e]
    exact fun ha hb => by rw [iso (fun i => (hx i).mpr i.2) ha hb, map_zero]
  filter_upwards [eventually_all.mpr (fun t => eventually_all.mpr (aux t))] with x h hx
  exact h {i | x i ≠ 0} (fun _ hi => hx _ hi) (fun _ => Iff.rfl)

end Corner

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
