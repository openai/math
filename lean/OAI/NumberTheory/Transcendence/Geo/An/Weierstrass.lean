module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Weierstrass division for holomorphic functions

Elementary Banach space approach. In a disk algebra, division with remainder
by the coordinate power is an invertible operator. Perturb this operator and
use analytic dependence.
-/

noncomputable section

open Filter Set Topology Metric Function

namespace OAI.NumberTheory.Transcendence.Analytic
namespace Disk

abbrev Radius := {r : ℝ // 0 < r}
variable {r : Radius}
abbrev B (r : Radius) := closedBall (0 : ℂ) r.1
abbrev b (r : Radius) := ball (0 : ℂ) r.1
abbrev CR (r : Radius) := C(B r, ℂ)

open Classical in
def clamp (r : Radius) (z : ℂ) : B r :=
  if h : z ∈ B r then ⟨z,h⟩ else ⟨0, mem_closedBall_self r.2.le⟩

theorem clamp_of {z : ℂ} (h : z ∈ B r) : clamp r z = ⟨z,h⟩ := dite_eq_left h

theorem continuousOn_clamp (r : Radius) : ContinuousOn (clamp r) (B r) :=
  IsInducing.subtypeVal.continuousOn_iff.mpr
    (continuousOn_id.congr fun _ h => congrArg Subtype.val (clamp_of h))

def D (r : Radius) : Subalgebra ℂ (CR r) where
  carrier := {f | DifferentiableOn ℂ (fun z => f (clamp r z)) (b r)}
  add_mem' := fun h h' => DifferentiableOn.add h h'
  mul_mem' := fun h h' => DifferentiableOn.mul h h'
  algebraMap_mem' := fun c => differentiableOn_const (c := c)

instance : IsClosed (D r : Set (CR r)) := by
  rw [isClosed_iff_forall_filter]
  intro f l _ hl ht
  have := (ContinuousMap.tendsto_iff_tendstoUniformly.mp (tendsto_id'.mpr ht)).comp (clamp r)
  exact (this.tendstoUniformlyOn (s := b r)).tendstoLocallyUniformlyOn.differentiableOn
    (le_principal_iff.mp hl) isOpen_ball

instance : CompleteSpace (D r) := IsClosed.completeSpace_coe (s := (D r : Set (CR r)))

def ev (z : ℂ) : D r →ₐ[ℂ] ℂ :=
  (ContinuousMap.evalAlgHom ℂ ℂ (clamp r z)).comp (D r).val

theorem diff (f : D r) : DifferentiableOn ℂ (fun z => ev z f) (b r) := f.2

theorem cont (f : D r) : ContinuousOn (fun z => ev z f) (B r) :=
  f.1.continuous.comp_continuousOn (continuousOn_clamp r)

theorem ext {f g : D r} (h : ∀ z ∈ B r, ev z f = ev z g) : f = g :=
  Subtype.ext (ContinuousMap.ext fun z => by
    have h' : f.1 (clamp r z) = g.1 (clamp r z) := h _ z.2
    rwa [clamp_of z.2] at h')

def mk (f : ℂ → ℂ) (c : ContinuousOn f (B r)) (a : DifferentiableOn ℂ f (b r)) : D r :=
  ⟨⟨_, continuousOn_iff_continuous_domRestrict.mp c⟩, a.congr (fun _ h =>
    congrArg f (congrArg Subtype.val (clamp_of (ball_subset_closedBall h))))⟩

theorem ev_mk {f : ℂ → ℂ} {c : ContinuousOn f (B r)} {a : DifferentiableOn ℂ f (b r)}
    {z : ℂ} (h : z ∈ B r) : ev z (mk f c a) = f z :=
  congrArg f (congrArg Subtype.val (clamp_of h))

theorem unit (f : D r) (h : ∀ z ∈ B r, ev z f ≠ 0) : IsUnit f := by
  rw [isUnit_iff_exists_inv]
  refine ⟨mk _ ((cont f).inv₀ h) ((diff f).inv (fun _ hb => h _ (ball_subset_closedBall hb))),
    ext fun z hz => ?_⟩
  rw [map_mul, ev_mk hz, map_one]
  exact mul_inv_cancel₀ (h _ hz)

def Z (r : Radius) : D r := mk id continuousOn_id differentiableOn_id

theorem ev_Z {z : ℂ} (h : z ∈ B r) : ev z (Z r) = z := ev_mk h

theorem B0 (r : Radius) : 0 ∈ B r := mem_closedBall_self r.2.le

theorem Z_cancel {f g : D r} (h : Z r * f = Z r * g) : f = g := by
  have aux {z} (hz : z ∈ B r) (hz0 : z ≠ 0) : ev z f = ev z g := by
    apply mul_left_cancel₀ hz0
    simpa only [map_mul, ev_Z hz] using congrArg (ev z) h
  refine ext fun z hz => ?_
  rcases eq_or_ne z 0 with rfl|hz0
  · have hb := closedBall_mem_nhds (0 : ℂ) r.2
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] 0)
      ((cont f).continuousAt hb).continuousWithinAt
      ((cont g).continuousAt hb).continuousWithinAt ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hb, self_mem_nhdsWithin] with z hz hz0
    exact aux hz hz0
  exact aux hz hz0

theorem exists_div (f : D r) :
    ∃ q, Z r * q + ev 0 f • (1 : D r) = f := by
  have hb := ball_mem_nhds (0 : ℂ) r.2
  refine ⟨mk _ ((continuousOn_dslope (closedBall_mem_nhds _ r.2)).mpr
    ⟨cont f, (diff f).differentiableAt hb⟩) ((Complex.differentiableOn_dslope hb).mpr (diff f)),
    ext fun z hz => ?_⟩
  rw [map_add, map_mul, ev_Z hz, ev_mk hz, map_smul, map_one, smul_eq_mul, mul_one]
  rw [← eq_sub_iff_add_eq]
  simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope (fun z => ev z f) 0 z

abbrev QR (r : Radius) (n : ℕ) := (D r) × (Fin n → ℂ)

open ContinuousLinearMap in
def T (n : ℕ) (f : D r) : QR r n →L[ℂ] D r :=
  ((mul ℂ _ f).comp (fst ..)) +
    ∑ i : Fin n, ((proj i).comp (snd ℂ (D r) (Fin n → ℂ))).smulRight (Z r ^ i.val)

variable {n : ℕ}

theorem T_apply (f : D r) (p : QR r n) :
    T n f p = f * p.1 + ∑ i, p.2 i • Z r ^ i.val := by
  simp [T]

theorem T_succ (f : D r) (p : QR r (n+1)) :
    T _ (Z r * f) p = Z r * T n f (p.1, p.2 ∘ Fin.succ) + p.2 0 • 1 := by
  simp only [T_apply, mul_assoc, mul_add, Finset.mul_sum, Function.comp_apply]
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, add_comm (p.2 0 • _), ← add_assoc]
  simp only [Fin.val_succ, pow_succ', mul_smul_comm]

theorem bijective (n : ℕ) (u : (D r)ˣ) : Bijective (T n (Z r ^ n * (u : D r))) := by
  induction n with
  | zero =>
    constructor
    · intro p q h
      refine Prod.ext ?_ (Subsingleton.elim ..)
      apply u.mul_right_inj.mp
      simpa only [T_apply, pow_zero, one_mul, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using h
    · exact fun f => ⟨((↑u⁻¹ : D r) * f, 0), by simp [T_apply]⟩
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    generalize Z r ^ n * (u : D r) = f at *
    constructor
    · intro p q h
      rw [T_succ, T_succ] at h
      have h0 : p.2 0 = q.2 0 := by simpa [ev_Z (B0 r)] using congrArg (ev 0) h
      rw [h0] at h
      have h' := ih.1 (Z_cancel (add_right_cancel h))
      exact Prod.ext (congrArg Prod.fst h' :) (funext (Fin.cases h0 fun i =>
        congrFun (congrArg Prod.snd h') i))
    · intro g
      obtain ⟨v, hv⟩ := exists_div g
      obtain ⟨⟨p,c⟩, rfl⟩ := ih.2 v
      refine ⟨(p, Fin.cons (ev 0 g) c), ?_⟩
      rw [T_succ]
      simpa [Function.comp_def] using hv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

open ContinuousLinearMap in
theorem solve {A C : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C]
    {F : E → A →L[ℂ] C} {g : E → C}
    (hF : AnalyticAt ℂ F x) (hx : Bijective (F x)) (hg : AnalyticAt ℂ g x) :
    ∃ a, AnalyticAt ℂ a x ∧ ∀ᶠ y in 𝓝 x, F y (a y) = g y := by
  let e := ContinuousLinearEquiv.ofBijective (F x)
    (LinearMap.ker_eq_bot.mpr hx.1) (LinearMap.range_eq_top.mpr hx.2)
  let H (y : E) : C →L[ℂ] C := (F y).comp e.symm.toContinuousLinearMap
  have hH : AnalyticAt ℂ H x :=
    ((precomp (τ := RingHom.id ℂ) C e.symm.toContinuousLinearMap).analyticAt _).comp hF
  have hu : IsUnit (H x) := by
    have : H x = 1 := ContinuousLinearMap.ext fun c => e.apply_symm_apply c
    rw [this]
    exact isUnit_one
  refine ⟨fun y => e.symm (Ring.inverse (H y) (g y)),
    (e.symm.toContinuousLinearMap.analyticAt _).comp
      (((apply ℂ C).analyticAt_bilinear _).comp₂ hg
        ((analyticOnNhd_inverse _ hu).comp hH)), ?_⟩
  filter_upwards [hH.continuousAt (Units.isOpen.mem_nhds hu)] with y hy
  change (H y * Ring.inverse (H y)) (g y) = g y
  rw [Ring.mul_inverse_cancel _ hy]
  rfl

open ContinuousLinearMap in
theorem analytic_T (n : ℕ) {F : E → D r} (hF : AnalyticAt ℂ F x) :
    AnalyticAt ℂ (fun y => T n (F y)) x := by
  unfold T
  apply AnalyticAt.add _ analyticAt_const
  let L : D r →L[ℂ] QR r n →L[ℂ] D r :=
    (precomp (D r) (fst ℂ (D r) (Fin n → ℂ))).comp (mul ℂ (D r))
  exact (ContinuousLinearMap.analyticAt (F := QR r n →L[ℂ] D r) L _).comp hF

variable [FiniteDimensional ℂ E]

def evalL (z : B r) : D r →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ z).comp (D r).toSubmodule.subtypeL

theorem analytic_eval {F : E → D r} (hF : AnalyticAt ℂ F x) :
    AnalyticAt ℂ (fun p : E × ℂ => ev p.2 (F p.1)) (x,0) := by
  apply analyticAt_prod_domain
  filter_upwards [continuousAt_fst hF.eventually_analyticAt,
    continuousAt_snd (ball_mem_nhds 0 r.2)] with p (hp : AnalyticAt ℂ F p.1)
    (hb : p.2 ∈ b r)
  have hm := isOpen_ball.mem_nhds hb
  refine ⟨?_, ?_, (diff _).differentiableAt hm⟩
  · have c : ContinuousAt (fun y : E × ℂ => (F y.1).val) p :=
      continuous_subtype_val.continuousAt.comp (hp.continuousAt.comp continuousAt_fst)
    exact c.eval (((continuousOn_clamp _).continuousAt
      (mem_of_superset hm ball_subset_closedBall)).comp continuousAt_snd)
  · exact (((evalL (clamp r p.2)).analyticAt _).comp hp).differentiableAt

theorem family {U : Set E} (hU : U ∈ 𝓝 x) {f : E × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (U ×ˢ B r)) :
    ∃ F : E → D r, AnalyticAt ℂ F x ∧
      ∀ᶠ y in 𝓝 x, ∀ z ∈ B r, ev z (F y) = f (y,z) := by
  classical
  have h (y : E) (hy : y ∈ U) : AnalyticOnNhd ℂ (fun z => f (y,z)) (B r) :=
    fun z hz => (hf _ ⟨hy,hz⟩).comp₂ analyticAt_const analyticAt_id
  let F (y : E) : D r := if hy : y ∈ U then mk _ (h y hy).continuousOn
    ((h y hy).differentiableOn.mono ball_subset_closedBall) else 0
  have e (y) (hy : y ∈ U) (z : B r) : (F y).1 z = f (y,z) := by
    simp only [F, dite_eq_left hy]
    rfl
  refine ⟨F, ?_, eventually_of_mem hU (fun y hy z hz => ?_)⟩
  case refine_2 =>
    simp only [F, dite_eq_left hy, ev_mk hz]
  have c : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_domRestrict, IsInducing.subtypeVal.continuous_iff]
    exact ContinuousMap.continuous_of_continuous_uncurry _
      ((hf.continuousOn.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
        (fun p => ⟨p.1.2, p.2.2⟩)).congr (fun p => (e _ p.1.2 p.2).symm))
  rw [analyticAt_iff_probe evalL (fun a b h => Subtype.ext (ContinuousMap.ext h))]
  filter_upwards [eventually_eventually_nhds.mpr hU] with y hy
  exact ⟨c.continuousAt hy, fun z =>
    ((hf (y,z) ⟨mem_of_mem_nhds hy,z.2⟩).comp₂ analyticAt_id analyticAt_const).congr
      (eventually_of_mem hy (fun _ hy => (e _ hy z).symm))⟩

variable {f g : E × ℂ → ℂ}

theorem box (hf : AnalyticAt ℂ f (x,0)) (hg : AnalyticAt ℂ g (x,0))
    (hn : analyticOrderAt (fun z => f (x,z)) 0 = n) :
    ∃ (r : Radius) (F G : E → D r) (u : (D r)ˣ), AnalyticAt ℂ F x ∧ AnalyticAt ℂ G x ∧
      F x = Z r ^ n * (u : D r) ∧
      (∀ᶠ y in 𝓝 x, ∀ z ∈ B r, ev z (F y) = f (y,z)) ∧
      (∀ᶠ y in 𝓝 x, ∀ z ∈ B r, ev z (G y) = g (y,z)) := by
  have hf0 : AnalyticAt ℂ (fun z => f (x,z)) 0 :=
    hf.comp₂ analyticAt_const analyticAt_id
  obtain ⟨v, hv, hv0, ef⟩ := hf0.analyticOrderAt_eq_natCast.mp hn
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp
    (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  obtain ⟨r₀,hr₀,e⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hV
    (hv.eventually_analyticAt.and ((hv.continuousAt.eventually_ne hv0).and ef)))
  let r : Radius := ⟨r₀,hr₀⟩
  obtain ⟨F,hF,eF⟩ := family (f := f) (r := r) hU
    (fun _ hp => (h ⟨hp.1, (e hp.2).1⟩).1)
  obtain ⟨G,hG,eG⟩ := family (f := g) (r := r) hU
    (fun _ hp => (h ⟨hp.1, (e hp.2).1⟩).2)
  have hvB : AnalyticOnNhd ℂ v (B r) := fun _ hz => (e hz).2.1
  have hu := unit (mk _ hvB.continuousOn (hvB.differentiableOn.mono ball_subset_closedBall))
    (fun z hz => (ev_mk hz).trans_ne (e hz).2.2.1)
  refine ⟨r,F,G,hu.unit,hF,hG,ext (fun z hz => ?_),eF,eG⟩
  rw [eF.self_of_nhds z hz, map_mul, map_pow, ev_Z hz, IsUnit.unit_spec, ev_mk hz]
  simpa only [sub_zero, smul_eq_mul] using (e hz).2.2.2

theorem aux (hf : AnalyticAt ℂ f (x,0)) (hg : AnalyticAt ℂ g (x,0))
    (hn : analyticOrderAt (fun z => f (x,z)) 0 = n) :
    ∃ (q : E × ℂ → ℂ) (r : Fin n → E → ℂ), AnalyticAt ℂ q (x,0) ∧ (∀ i, AnalyticAt ℂ (r i) x) ∧
      (∀ᶠ z in 𝓝 (x,0), g z = f z * q z + ∑ i, r i z.1 * z.2 ^ i.val) ∧
      ((∀ z, g (x,z) = z^n) → q (x,0) ≠ 0 ∧ ∀ i, r i x = 0) := by
  obtain ⟨r,F,G,u,hF,hG,hx,eF,eG⟩ := box hf hg hn
  have hb : Bijective (T n (F x)) := hx.symm ▸ bijective n u
  obtain ⟨p,hp,he⟩ := solve (analytic_T n hF) hb hG
  have h₁ : AnalyticAt ℂ (fun y => (p y).1) x :=
    analyticAt_fst.comp hp
  have h₂ : AnalyticAt ℂ (fun y => (p y).2) x :=
    analyticAt_snd.comp hp
  refine ⟨_, fun i y => (p y).2 i, analytic_eval h₁,
    analyticAt_pi_iff.mp h₂, ?_, ?_⟩
  · filter_upwards [continuousAt_fst.eventually ((eF.and eG).and he),
      continuousAt_snd (closedBall_mem_nhds 0 r.2)]
      with ⟨y,z⟩ ⟨⟨ef,eg⟩,et⟩ (hz : z ∈ B r)
    rw [← ef z hz, ← eg z hz, ← et, T_apply]
    simp only [map_add, map_mul, map_sum, map_smul, map_pow, ev_Z hz, smul_eq_mul]
  · intro hz
    have hGx : G x = Z r ^ n := ext fun z h => by
      rw [map_pow, ev_Z h, eG.self_of_nhds z h, hz]
    have px : p x = ((↑u⁻¹ : D r),0) := hb.1 (by
      rw [he.self_of_nhds, hGx, T_apply, hx]
      simp)
    simpa [px] using (u⁻¹.isUnit.map (ev 0)).ne_zero

end Disk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {f g : E × ℂ → ℂ} {n : ℕ}

/-- Weierstrass division. -/
public theorem weierstrass_division (hf : AnalyticAt ℂ f (x,0)) (hg : AnalyticAt ℂ g (x,0))
    (hn : analyticOrderAt (fun z => f (x,z)) 0 = n) :
    ∃ (q : E × ℂ → ℂ) (r : Fin n → E → ℂ), AnalyticAt ℂ q (x,0) ∧
      (∀ i, AnalyticAt ℂ (r i) x) ∧
      ∀ᶠ z in 𝓝 (x,0), g z = f z * q z + ∑ i, r i z.1 * z.2 ^ i.val := by
  obtain ⟨q,r,hq,hr,e,_⟩ := Disk.aux hf hg hn
  exact ⟨q,r,hq,hr,e⟩

/-- Weierstrass preparation. -/
public theorem weierstrass_preparation (hf : AnalyticAt ℂ f (x,0))
    (hn : analyticOrderAt (fun z => f (x,z)) 0 = n) :
    ∃ (q : E × ℂ → ℂ) (r : Fin n → E → ℂ), AnalyticAt ℂ q (x,0) ∧
      (∀ i, AnalyticAt ℂ (r i) x) ∧ q (x,0) ≠ 0 ∧ (∀ i, r i x = 0) ∧
      ∀ᶠ z in 𝓝 (x,0), f z = q z * (z.2 ^ n + ∑ i, r i z.1 * z.2 ^ i.val) := by
  obtain ⟨q,r,hq,hr,e,h⟩ := Disk.aux (g := fun z => z.2 ^ n) hf (analyticAt_snd.pow _) hn
  obtain ⟨hq₀,hr₀⟩ := h (fun _ => rfl)
  refine ⟨fun z => (q z)⁻¹, fun i y => -r i y, hq.inv hq₀, fun i => (hr i).neg,
    inv_ne_zero hq₀, by simp [hr₀], ?_⟩
  filter_upwards [e, hq.continuousAt.eventually_ne hq₀] with z ez hz
  rw [ez]
  simp only [neg_mul, Finset.sum_neg_distrib, add_neg_cancel_right]
  rw [mul_comm (f z), inv_mul_cancel_left₀ hz]

end OAI.NumberTheory.Transcendence.Analytic
