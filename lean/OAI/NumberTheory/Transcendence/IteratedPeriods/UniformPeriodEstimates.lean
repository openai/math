module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FlagLimits
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VMonodromy
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSDefs
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart
import Mathlib.Analysis.Complex.PhragmenLindelof
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.VFuture
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.VMonodromy
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc

/-!
# Uniform estimates for shifted period flags

At large imaginary height, shifted period flags and their limits are
positive, with a uniform bound on their Hodge lengths. The threshold
is independent of the particular variation.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

open Matrix Filter Metric MumfordTate.Spec
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS (Horizontal)
open MumfordTate.Spec.Pairing
open NormedSpace (exp)
open scoped Topology Matrix.Norms.Operator

variable {n : Type} [DecidableEq n] [Fintype n]
    {B : Pairing n} {F G F' : Filtration n} {g g' : Mat n} {U : Set (Mat n)}

public lemma compose_gauges (h : B.Gauge F G g) (h' : B.Gauge G F' g') : B.Gauge F F' (g'*g) :=
  ⟨h'.isom.mul h.isom, by rw [push_mul, h.push, h'.push]⟩

/-- A nearby point on a horizontal polarized period map has a nearby gauge. -/
public lemma exists_nearby_gauge (hf : B.Positive F) (hu : U ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
        {f : E → Filtration n} {x : E} {r : ℝ}, 0 < r →
        (∀ y ∈ ball x r, B.Positive (f y) ∧ Horizontal f y) →
        ∀ {g}, B.Gauge F (f x) g → ∀ z, dist z x ≤ δ * r →
        ∃ m ∈ U, B.Gauge F (f z) (g*m) := by
  obtain ⟨δ,hδ,hδ',exists_gauge_nearby_untwisted⟩ := disc hf hu
  refine ⟨δ,hδ,hδ',?_⟩
  intro E _ _ f x r hr h g hg z hz
  let d := (δ : ℂ)⁻¹ • (z - x)
  let l (t : ℂ) := x + t • d
  have ld : l δ = z := by simp [l,d,smul_smul,hδ.ne']
  have ok t (ht : ‖t‖ < 1) : l t ∈ ball x r := by
    unfold l
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    apply lt_of_le_of_lt _ (mul_lt_of_lt_one_left hr ht)
    unfold d
    gcongr
    rwa [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ.le,
      inv_mul_le_iff₀ hδ, ← dist_eq_norm]
  have al (t : ℂ) : AnalyticAt ℂ l t := by unfold l; fun_prop
  have inv := hg.isom.inv
  obtain ⟨m,mu,hm,e⟩ := exists_gauge_nearby_untwisted (fun t => push g⁻¹ (f (l t)))
    (by rw [show l 0 = x by simp [l], ← hg.push, ← push_mul, mat_inv_mul hg.unit, push_one])
    (fun t ht => (h _ (ok t ht)).1.push inv)
    (fun t ht => horizontal_push ((h _ (ok t ht)).2.comp (al t)) inv.isUnit)
  refine ⟨m,mu,hg.isom.mul hm,?_⟩
  rw [push_mul, e, ← push_mul, mat_mul_inv hg.unit, push_one, ld]

local notation "Line" => Unit → ℂ
variable {f : (Line) → Filtration n} {N : Unit → Mat n}

lemma hodgeLength_le_of_gauges (hf : B.Positive F) {m : Mat n}
    (hm : ∀ x, B.lengthSq F (m *ᵥ x) ≤ 2 * B.lengthSq F x)
    (hg : B.Gauge F G g') (hg' : B.Gauge F G (g*m)) (u : IsUnit g)
    (x : n → ℂ) : B.lengthSq F ((g⁻¹*g') *ᵥ x) ≤ 2 * B.lengthSq F x := by
  obtain ⟨y,hy⟩ := mat_surj hg'.unit (g' *ᵥ x)
  rw [← hg.length hf x, ← mulVec_mulVec, ← hy, hg'.length hf,
    mulVec_mulVec, ← mul_assoc, mat_inv_mul u, one_mul]
  exact hm y

lemma high_of_mem_centered_ball {z : Line} (w : Line) (hw : w ∈ ball z (z ()).im) : High 0 w := by
  intro ⟨⟩
  have lt : (z () - w ()).im < (z ()).im :=
    (Complex.im_le_norm _).trans_lt ((norm_le_pi_norm (z-w) ()).trans_lt (by
      rwa [← dist_eq_norm, dist_comm]))
  simpa using lt

/- Bounded steps for untwisted frames need only one large power of the monodromy. -/

lemma exists_gauge_nearby_untwisted (hf : B.Positive F) (hu : U ∈ 𝓝 1) :
    ∀ᶠ z in deep Unit, ∀ {N f} (d : B.LogTube N f F),
      ∀ A, d.Frame z A → ∀ w : Line, ‖w () - z ()‖ ≤ 2 →
      ∃ m ∈ U, d.Frame w (A*m) := by
  obtain ⟨S,hS,V,hV,sub⟩ := mem_nhds_prod_iff.mp
    ((continuous_mul.tendsto ((1 : Mat n),1)) (show U ∈ 𝓝 (1*1) by simpa))
  obtain ⟨δ,hδ,_,move⟩ := exists_nearby_gauge hf (inter_mem hV (eventually_iff.mp hf.length_near))
  obtain ⟨C,hC⟩ := hf.length_bounded
  obtain ⟨ε,hε,he⟩ := ll_small C hS
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have kp : (0 : ℝ) < k := lt_trans (by positivity) hk
  have kn : (k : ℂ) ≠ 0 := by exact_mod_cast kp.ne'
  filter_upwards [eventually_high 0, eventually_high (max (k:ℝ) 2 / δ)]
    with z hz hz' N f d A hA w hw
  have hg : B.Gauge F (f z) (shift N z * A) := hA
  have jump := move (hz ()) (fun y hy =>
    ⟨d.tube.pos y (high_of_mem_centered_ball y hy), d.tube.horiz y (high_of_mem_centered_ball y hy)⟩) hg
  obtain ⟨zk,zw⟩ := max_lt_iff.mp ((div_lt_iff₀' hδ).mp (hz' ()))
  let g := shift N z * A
  have bd : ‖g⁻¹ * exp (N ()) ^ k * g‖ ≤ C := by
    obtain ⟨m,hm,h⟩ := jump (z + Pi.single () k) (by simpa [dist_eq_norm, Pi.norm_single] using zk.le)
    rw [mul_assoc]
    apply hC
    exact hodgeLength_le_of_gauges hf hm.2 (compose_gauges hg ⟨(d.tube.isom ()).pow k,
      (d.tube.step_nat hz () k).symm⟩) h hg.unit
  have qS : g⁻¹ * shift N (z-w) * g ∈ S := by
    have small : ‖(z () - w ()) / (k : ℂ)‖ < ε := by
      rw [norm_div, Complex.norm_natCast, div_lt_iff₀ kp, norm_sub_rev]
      exact hw.trans_lt ((div_lt_iff₀' hε).mp hk)
    have out := he _ small _ bd
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ,
      ll_exp ((d.logs.nil ()).smul _) hg.unit,
      ← smul_mul_assoc, ← mul_smul_comm, smul_smul, div_mul_cancel₀ _ kn,
      Matrix.exp_conj' _ _ hg.unit] at out
    simpa [shift, pencil]
  obtain ⟨m,hm,e⟩ := jump w (by
    rw [dist_eq_norm]
    exact ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun | () => hw)).trans zw.le)
  refine ⟨_, sub (a := (_,m)) ⟨qS,hm.1⟩, ?_⟩
  have eq : A * g⁻¹ = shift N (-z) := by
    apply (shift_unit N z).mul_right_inj.mp
    rw [← mul_assoc, shift_neg, mat_mul_inv (shift_unit ..), mat_mul_inv hg.unit]
  rw [LogTube.Frame, ← mul_assoc A, ← mul_assoc A, ← mul_assoc A, eq, ← mul_assoc,
    ← mul_assoc, ← d.logs.shift_add, ← d.logs.shift_add]
  simpa [show w + (-z+(z-w)) = 0 by abel]

lemma norm_le_of_horizontal_boundary {g : (Line) → Mat n} {c ε : ℝ}
    (h : ∀ w : Line, c ≤ (w ()).im → AnalyticAt ℂ g w ∧ ‖g w‖ ≤ 1)
    (edge : ∀ w : Line, c = (w ()).im → ‖g w‖ ≤ ε)
    (w : Line) (hw : c ≤ (w ()).im) : ‖g w‖ ≤ ε := by
  let l (a : ℂ) : Line := fun _ => Complex.I * (a + c)
  let z := -(Complex.I * w ()) - c
  have hz : 0 ≤ z.re := by simpa [z]
  rw [← show l z = w by funext i; cases i; simp [l,z,← mul_assoc]]
  have ok (x : ℂ) (hx : 0 ≤ x.re) := h (l x) (by simpa [l])
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real
    (f := g ∘ l) ?_ ?_ ?_ (fun x => edge _ (by simp [l])) hz
  · apply DifferentiableOn.diffContOnCl
    intro x hx
    have le := (isClosed_le continuous_const Complex.continuous_re).closure_subset_iff.mpr
      (show {y : ℂ | 0 < y.re} ⊆ {y : ℂ | 0 ≤ y.re} from
        fun x h => le_of_lt (show 0 < x.re from h)) hx
    have al : AnalyticAt ℂ l x := by
      apply AnalyticAt.pi (f := fun _ a => Complex.I * (a+c))
      exact fun _ => analyticAt_const.mul (analyticAt_id.add analyticAt_const)
    exact ((ok x le).1.comp al).differentiableAt.differentiableWithinAt
  · refine ⟨0, by norm_num, 0, Asymptotics.isBigO_iff.mpr ⟨1,
      eventually_inf_principal.mpr (.of_forall fun x hx => ?_)⟩⟩
    simpa using (ok x (le_of_lt hx)).2
  · exact ⟨1, (eventually_ge_atTop 0).mono fun x hx => (ok _ (by simpa)).2⟩

lemma of_eventually_high {p : (Line) → Prop} (h : ∀ᶠ z in deep Unit, p z)
    {c : ℝ} (exists_gauge_nearby_untwisted : ∀ z, High c z → p (fun i => z i + Complex.I) → p z)
    (z : Line) (hz : High c z) : p z := by
  obtain ⟨r,h⟩ := eventually_deep_iff.mp h
  obtain ⟨k,hk⟩ := exists_nat_gt (r - (z ()).im)
  induction k generalizing z with
  | zero => exact h z (fun | () => by simpa using hk)
  | succ k ih =>
    apply exists_gauge_nearby_untwisted z hz
    apply ih
    · intro i; simpa using (hz i).trans (lt_add_one _)
    · simpa [sub_eq_add_neg] using show r - ((z ()).im + 1) < k by
        push_cast at hk
        linarith

/-- The height threshold for controlling all later points is uniform across variations. -/
lemma exists_gauge_for_later_point (hf : B.Positive F) (hu : U ∈ 𝓝 1) :
    ∀ᶠ z in deep Unit, ∀ {N f} (d : B.LogTube N f F),
      ∀ A, d.Frame z A → ∀ w, (z ()).im ≤ (w ()).im →
      ∃ g ∈ U, untwist N f w = push (A*g) F := by
  have coarse := hf.chartAt (closedBall_mem_nhds _ zero_lt_one)
  obtain ⟨S,hS,V,hV,sub⟩ := mem_nhds_prod_iff.mp
    (eventually_iff.mp ((continuous_mul.tendsto ((1 : Mat n),1)).eventually
      (by rw [one_mul]; exact coarse)))
  obtain ⟨ε,hε,small⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hV hu)
  let J := closedBall (1 : Mat n) ε
  have fine := hf.chartAt (show J ∈ 𝓝 1 from closedBall_mem_nhds _ hε)
  obtain ⟨c,h⟩ := eventually_deep_iff.mp
    ((eventually_high 0).and (exists_gauge_nearby_untwisted hf (inter_mem hS (eventually_iff.mp fine))))
  filter_upwards [eventually_high c] with b hb N f d
  let p z := ∀ A, d.Frame z A → ∀ w, (z ()).im ≤ (w ()).im →
    ∃ g ∈ V ∩ U, untwist N f w = push (A*g) F
  suffices p b from fun A hA w hw =>
    let ⟨g,hg,e⟩ := this A hA w hw
    ⟨g,hg.2,e⟩
  refine of_eventually_high (p := p) ((d.future (inter_mem hV hu)).mono fun _ hh A hA w hw =>
    hh A hA w (fun | () => hw)) ?_ b hb
  intro z hz ih A hA
  obtain ⟨hz,hs⟩ := h z hz
  let G w := push A⁻¹ (untwist N f w)
  have high w (hw : (z ()).im ≤ (w ()).im) : High 0 w := fun | () => (hz ()).trans_le hw
  have cancel w m (e : untwist N f w = push (A*m) F) : G w = push m F := by
    unfold G
    rw [e, ← push_mul, ← mul_assoc, mat_inv_mul hA.unit, one_mul]
  let K := closedBall (1 : Mat n) 1
  have band w (hw : (z ()).im ≤ (w ()).im) (le : (w ()).im ≤ (z ()).im + 1) :
      hf.ChartAt (G w) K ∧ hf.ChartAt (G w) J := by
    obtain ⟨t,e,track⟩ := LogTube.exists_track (z := z) (w := w) (fun | () => hw)
    obtain ⟨m,hm,ht⟩ := hs d A hA t (by
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [Complex.sub_re, Complex.sub_im, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (track ()).1)]
      obtain ⟨_,et⟩ := qexp_eq_iff.mp e ()
      have ei : (t ()).im = (w ()).im := by simp [et]
      linarith only [(track ()).2, le, ei])
    have eg := d.periodic (high _ hw) (high _ (track ()).1) e.symm
    rw [cancel _ _ (eg.trans ht.eqn)]
    exact ⟨by rw [← mul_one m]; exact sub (a := (m,1)) ⟨hm.1, mem_of_mem_nhds hV⟩, hm.2⟩
  have chart w (hw : (z ()).im ≤ (w ()).im) : hf.ChartAt (G w) K := by
    rcases le_total (w ()).im _ with le | le
    · exact (band w hw le).1
    obtain ⟨m,hm,hf⟩ := hs d A hA (fun i => z i + Complex.I) (by simp)
    obtain ⟨g,hg,e⟩ := ih _ hf w (by simpa)
    rw [mul_assoc] at e
    rw [cancel _ _ e]
    exact sub (a := (m,g)) ⟨hm.1, hg.1⟩
  intro w hw
  refine ⟨_, small ?_, by rw [push_mul, (chart w hw).push]; unfold G
                          rw [← push_mul, mat_mul_inv hA.unit, push_one]⟩
  rw [mem_closedBall, dist_eq_norm]
  refine norm_le_of_horizontal_boundary (g := fun w => hf.lift (G w) - 1) ?_ ?_ w hw
  · intro u hu
    have framed : FramedAt G u :=
      (d.framed (high u hu)).push analyticAt_const (mat_inv_unit hA.unit)
    rw [← dist_eq_norm]
    exact ⟨(framed.lift (chart u hu)).sub analyticAt_const, (chart u hu).mem⟩
  · intro u hu
    rw [← dist_eq_norm]
    exact (band u hu.le (by rw [← hu]; exact (lt_add_one _).le)).2.mem

/-- Positivity and Hodge length bounds for limits of shifted periods at later points. -/
@[expose] public def LaterPeriodsBound (B : Pairing n) (N : Unit → Mat n)
    (f : (Line) → Filtration n) (z : Line) : Prop :=
  ∀ {α : Type} {l : Filter α} [l.NeBot] (w : α → (Line)) (G : Filtration n),
    (∀ᶠ t in l, (z ()).im ≤ (w t ()).im) →
    ConvergesByGauges l (fun t => push (shift N (z-w t)) (f (w t))) G →
    B.Positive G ∧ ∀ x, B.lengthSq G x ≤ 2 * B.lengthSq (f z) x

lemma laterPeriodsBound_eventually_of_polarization (hf : B.Positive F) :
    ∀ᶠ z in deep Unit, ∀ {N f}, B.LogTube N f F → LaterPeriodsBound B N f z := by
  have ti : Tendsto (fun g : Mat n => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using! (mat_inv_analytic (isUnit_one (M := Mat n))).continuousAt.tendsto
  have near := hf.near_isom (eventually_iff.mp (ti.eventually hf.length_near))
  obtain ⟨S,hS,V,hV,sub⟩ := mem_nhds_prod_iff.mp
    (eventually_iff.mp ((continuous_mul.tendsto ((1 : Mat n),1)).eventually
      (by rw [one_mul]; exact near)))
  filter_upwards [eventually_high 0, exists_gauge_for_later_point hf hV] with z hz h N f d α l ne w G hw cr
  obtain ⟨A,hA⟩ := d.frame hz
  let g := shift N z * A
  have hg : B.Gauge F (f z) g := hA
  obtain ⟨r,tr,e⟩ := cr.map (mat_inv_unit hg.unit)
  obtain ⟨t,hi,et,rt,ut⟩ := (hw.and (e.and
    (((ti.comp tr).eventually (eventually_iff.mpr hS)).and
      (tr.eventually (Units.isOpen.eventually_mem isUnit_one))))).exists
  obtain ⟨m,hm,eq⟩ := h d A hA _ hi
  rw [untwist] at eq
  dsimp only at et
  rw [sub_eq_add_neg, d.logs.shift_add, push_mul, eq, push_mul, ← push_mul _ A,
    ← push_mul, mat_inv_mul hg.unit, push_one] at et
  obtain ⟨u,hu,iso,eu⟩ := sub (a := ((r t)⁻¹,m)) ⟨rt,hm⟩
  have eG : G = push (g*u) F := by
    rw [push_mul, eu, push_mul _ m, et, ← push_mul _ (r t), mat_inv_mul ut,
      push_one, ← push_mul, mat_mul_inv hg.unit, push_one]
  have bg : B.Gauge F G (g*u) := ⟨hg.isom.mul iso, eG.symm⟩
  constructor
  · exact eG.symm ▸ hf.push bg.isom
  · intro x
    obtain ⟨y,rfl⟩ := mat_surj bg.unit x
    rw [bg.length hf, ← mulVec_mulVec, hg.length hf]
    simpa only [mulVec_mulVec, mat_inv_mul iso.isUnit, one_mulVec] using hu (u *ᵥ y)

lemma laterPeriodsBound_eventually_of_degrees (B : Pairing n) (p : n → ℤ) :
    ∀ᶠ z in deep Unit, ∀ {N f F}, B.LogTube N f F → ∀ S, PolarizedFlagFrame B F p S → LaterPeriodsBound B N f z := by
  by_cases h : ∃ G R, PolarizedFlagFrame B G p R
  · obtain ⟨G,R,hR⟩ := h
    filter_upwards [laterPeriodsBound_eventually_of_polarization hR.positive] with z hz N f F d S hS
    refine hz ⟨d.logs, d.tube, hR.positive, ?_, d.tube.horiz⟩
    intro w hw
    obtain ⟨_,hg⟩ := d.variation.gauge w hw
    exact ⟨_, compose_gauges ⟨hS.isom hR, hS.transport hR⟩ hg⟩
  · exact .of_forall fun _ _ _ _ _ _ hS => (h ⟨_,_,hS⟩).elim

public theorem laterPeriodsBound_eventually (B : Pairing n) :
    ∃ C : ℝ, ∀ z : Line, High C z → ∀ {N f}, B.Logs N →
        B.Tube (fun i => exp (N i)) f → LaterPeriodsBound B N f z := by
  apply eventually_deep_iff.mp
  filter_upwards [eventually_all.mpr (fun p : n → B.steps =>
    laterPeriodsBound_eventually_of_degrees B (fun i => p i))] with z h N f hl ht
  obtain ⟨F,v⟩ := ht.variation
  obtain ⟨p,S,hS⟩ := PolarizedFlagFrame.of_positive v.ref
  exact h (fun i => ⟨_, hS.step i⟩) ⟨hl,ht,v⟩ S hS

end OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
