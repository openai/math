module

public import OAI.NumberTheory.Transcendence.Curves.Punctured
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Moderate growth from regular singularity

For multivalued solutions of a linear ODE in a punctured disk, we need
moderate growth *along some choice among the solution branches at each
point*. In fact we don't require such a choice to be continuous etc.
This file proves the estimate by Gronwall along each radial line, starting
on a fixed circle inside the disk. Rather than assuming a specific ODE,
we assume its consequence, a suitable bound for the derivative.

Branches are given by path classes in a punctured plane. We allow a
reparametrization of the domain, e.g., to work at infinity.
-/

@[expose] public section
noncomputable section

open Filter Asymptotics Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

open Curves

variable {E : Type*} [NormedAddCommGroup E]

/-- At most polynomial growth in `‖z - a‖⁻¹` as `z` approaches `a`. -/
def Moderate (f : ℂ → E) (a : ℂ) : Prop :=
  ∃ n : ℕ, f =O[𝓝[≠] a] (fun z => (z - a)⁻¹ ^ n)

variable {a : ℂ}

namespace Moderate

variable {f g : ℂ → E}

theorem congr (hf : Moderate f a) (e : f =ᶠ[𝓝[≠] a] g) : Moderate g a :=
  hf.imp fun _ h => h.congr' e .rfl

theorem of_isBigO {F : Type*} [NormedAddCommGroup F] {k : ℂ → F}
    (hf : Moderate f a) (h : k =O[𝓝[≠] a] f) : Moderate k a :=
  hf.imp fun _ => h.trans

theorem of_continuousAt (h : ContinuousAt f a) : Moderate f a :=
  ⟨0, by simpa using (h.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ⟩

protected theorem const (y : E) : Moderate (fun _ => y) a := of_continuousAt continuousAt_const

theorem eventually (hf : Moderate f a) :
    ∀ᶠ n : ℕ in atTop, f =O[𝓝[≠] a] (fun z => (z - a)⁻¹ ^ n) := by
  obtain ⟨m, hm⟩ := hf
  filter_upwards [eventually_ge_atTop m] with n hn
  refine hm.trans (.of_bound 1 ?_)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a zero_lt_one)] with z hz hz'
  have hp : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hl := (mem_ball_iff_norm.mp hz').le
  rw [one_mul, norm_pow, norm_pow, norm_inv]
  exact pow_le_pow_right₀ ((one_le_inv₀ hp).mpr hl) hn

theorem add (hf : Moderate f a) (hg : Moderate g a) :
    Moderate (fun z => f z + g z) a := by
  obtain ⟨n, hn, hn'⟩ := (hf.eventually.and hg.eventually).exists
  exact ⟨n, hn.add hn'⟩

theorem neg (hf : Moderate f a) : Moderate (fun z => -f z) a :=
  hf.imp fun _ h => h.neg_left

theorem mul {F : Type*} [NormedRing F] {u v : ℂ → F}
    (hu : Moderate u a) (hv : Moderate v a) : Moderate (fun z => u z * v z) a := by
  obtain ⟨m, hm⟩ := hu
  obtain ⟨n, hn⟩ := hv
  exact ⟨m + n, by simpa only [pow_add] using hm.mul hn⟩

theorem sum {ι : Type*} {s : Finset ι} {u : ι → ℂ → E}
    (h : ∀ i ∈ s, Moderate (u i) a) : Moderate (fun z => ∑ i ∈ s, u i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Moderate

/-- Polynomial Gronwall along an outward-running parameter. -/
lemma power_bound [NormedSpace ℝ E] {f : ℝ → E} {K R C : ℝ} {n : ℕ}
    (h : ∀ t, R ≤ t → ∃ d, HasDerivAt f d t ∧ t * ‖d‖ ≤ K * ‖f t‖)
    (hR : 0 < R) (hC : 0 < C) (h0 : ‖f R‖ ≤ C * R ^ n) (hn : K < n) :
    ∀ u, R ≤ u → ‖f u‖ ≤ C * u ^ n := by
  intro u hu
  have d (t : ℝ) (ht : R ≤ t) : HasDerivAt f (deriv f t) t := by
    obtain ⟨y, hy, -⟩ := h t ht
    rw [hy.deriv]
    exact hy
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (fun t ht => (d t ht.1).continuousAt.continuousWithinAt)
    (f' := deriv f)
    (fun t ht => (d t ht.1).hasDerivWithinAt)
    (B := fun t => C * t ^ n) (B' := fun t => C * (n * t ^ (n - 1))) h0
    (fun t => (hasDerivAt_pow n t).const_mul C) ?_
    (right_mem_Icc.mpr hu)
  intro t ht he
  have hp := hR.trans_le ht.1
  obtain ⟨y, hy, hy'⟩ := h t ht.1
  rw [hy.deriv, ← mul_lt_mul_iff_right₀ hp]
  apply hy'.trans_lt
  rw [he]
  apply (mul_lt_mul_of_pos_right hn (mul_pos hC (pow_pos hp n))).trans_eq
  cases n with
  | zero => simp
  | succ n => rw [pow_succ, Nat.add_sub_cancel]; ring

variable {S : Finset ℂ} {x : U S}

open Path.Homotopic.Quotient Metric in
/-- Continue a path class over a convex parameter domain. -/
lemma continue_on_convex [NormedSpace ℝ E] {s : Set E} {y : E → U S} {u : E}
    (hs : Convex ℝ s) (ho : IsOpen s) (hy : ContinuousOn y s)
    (hu : u ∈ s) (p : πpath x (y u)) :
    ∃ q : ∀ t, πpath x (y t), q u = p ∧
      ∀ t ∈ s, ∀ᶠ t' in 𝓝 t, q t' = (q t).trans (direct (y t) (y t')) := by
  classical
  let Y : C(s, U S) := ⟨fun t => y t, hy.domRestrict⟩
  let path (t t' : s) := segPath t t' (hs.segment_subset t.prop t'.prop)
  let q (t : E) : πpath x (y t) := if ht : t ∈ s then
    p.trans ((path ⟨u, hu⟩ ⟨t, ht⟩).map Y) else direct x _
  refine ⟨q, ?_, fun t ht => ?_⟩
  · simp [q, hu, path]
    exact trans_refl p
  obtain ⟨r, hr, hr'⟩ := isOpen_iff.mp (isOpen_U S) _ (y t).prop
  have h := (continuous_subtype_val.continuousAt.comp
    (hy.continuousAt (ho.mem_nhds ht))).preimage_mem_nhds (ball_mem_nhds _ hr)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ho.mem_nhds ht, ball_mem_nhds t hδ] with t' ht' ht'δ
  have e : (path ⟨t, ht⟩ ⟨t', ht'⟩).map Y = direct (y t) (y t') := by
    dsimp only [path]
    rw [segPath, ← mk_map]
    refine eq_direct (convex_ball ..) hr' fun b => ?_
    exact hδ' ((convex_ball ..).segment_subset (mem_ball_self hδ) ht'δ
      (segPathRep_mem (x := (⟨t, ht⟩ : s)) (y := ⟨t', ht'⟩) _ b))
  dsimp only [q]
  rw [dite_eq_left ht, dite_eq_left ht', ← e, trans_assoc, ← πpath.map_trans]
  congr 2
  exact πpath.allEq_of_convex hs _ _

variable {y : ℂ → U S} {f : ∀ z, πpath x (y z) → E}

lemma compact_branch_bound {s : Set ℂ} (hs : IsCompact s)
    (h : ∀ z ∈ s, ∃ p : πpath x (y z),
      ContinuousAt (fun w => f w (p.trans (direct (y z) (y w)))) z) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ s, ∃ p, ‖f z p‖ ≤ M := by
  refine hs.induction_on (p := fun t => ∃ M : ℝ, 0 < M ∧ ∀ z ∈ t, ∃ p, ‖f z p‖ ≤ M)
    ⟨1, zero_lt_one, by simp⟩ ?_ ?_ ?_
  · rintro u v huv ⟨M, hM, hb⟩
    exact ⟨M, hM, fun z hz => hb z (huv hz)⟩
  · rintro u v ⟨M, hM, hu⟩ ⟨N, _, hv⟩
    refine ⟨max M N, lt_max_of_lt_left hM, ?_⟩
    rintro z (hz|hz)
    · exact (hu z hz).imp fun _ => le_max_of_le_left
    exact (hv z hz).imp fun _ => le_max_of_le_right
  · intro z hz
    obtain ⟨p, hp⟩ := h z hz
    obtain ⟨M, hM⟩ := exists_gt ‖f z (p.trans (direct (y z) (y z)))‖
    exact ⟨_, hp.norm.continuousWithinAt.preimage_mem_nhdsWithin (gt_mem_nhds hM),
      M, (norm_nonneg _).trans_lt hM, fun _ hw => ⟨_, le_of_lt hw⟩⟩

open Metric

variable [NormedSpace ℂ E]

/-- Some choice of branches gives moderate growth if we have a
regular-singular type estimate on derivatives. -/
theorem moderate_branch {K : ℝ}
    (h : ∀ᶠ z in 𝓝[≠] a, ContinuousAt y z ∧ ∀ p : πpath x (y z), ∃ d,
      HasDerivAt (fun w => f w (p.trans (direct (y z) (y w)))) d z ∧
      ‖z - a‖ * ‖d‖ ≤ K * ‖f z p‖) :
    ∃ p : ∀ z, πpath x (y z), Moderate (fun z => f z (p z)) a := by
  classical
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨n, hn⟩ := exists_nat_gt K
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.mp h
  have hrp := inv_pos.mpr hr
  obtain ⟨R, hR⟩ := exists_gt r⁻¹
  have hRp := hrp.trans hR
  have hδ := inv_pos.mpr hRp
  obtain ⟨M, hM, hM'⟩ := compact_branch_bound (f := f) (isCompact_sphere a R⁻¹) (by
    intro z hz
    have hz' : z ∈ ball a r ∩ {a}ᶜ := by
      rw [mem_sphere] at hz
      refine ⟨?_, dist_pos.mp (hδ.trans_eq hz.symm)⟩
      rwa [mem_ball, hz, inv_lt_comm₀ hRp hr]
    obtain ⟨d, hd, -⟩ := (hr' hz').2 (direct x _)
    exact ⟨_, hd.continuousAt⟩)
  let C := M / R ^ n
  have hC : 0 < C := div_pos hM (pow_pos hRp n)
  have hC' : C * R ^ n = M := div_mul_cancel₀ M (pow_pos hRp n).ne'
  suffices bound : ∀ z ∈ ball a R⁻¹ ∩ {a}ᶜ, ∃ p, ‖f z p‖ ≤ C * ‖z - a‖⁻¹ ^ n by
    let : ∀ z, Nonempty (πpath x (y z)) := fun _ => ⟨direct _ _⟩
    choose! p hp using bound
    refine ⟨p, n, .of_bound C (Metric.mem_nhdsWithin_iff.mpr ⟨_, hδ, fun z hz => ?_⟩)⟩
    simpa only [Set.mem_ofPred_eq, norm_pow, norm_inv] using hp z hz
  intro z hz
  -- Radial path
  let u := ‖z - a‖⁻¹
  have hz' : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
  have hu : R ≤ u := ((lt_inv_comm₀ hRp hz').mpr (mem_ball_iff_norm.mp hz.1)).le
  let v := u • (z - a)
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (hRp.le.trans hu)]
    exact inv_mul_cancel₀ hz'.ne'
  let w (t : ℝ) := a + t⁻¹ • v
  have hwu : w u = z := by
    dsimp only [w, v]
    rw [inv_smul_smul₀ (hRp.trans_le hu).ne', add_sub_cancel]
  have rad {t : ℝ} (ht : 0 < t) : ‖w t - a‖ = t⁻¹ := by
    dsimp only [w]
    rw [add_sub_cancel_left, norm_smul, hv, mul_one]
    exact Real.norm_of_nonneg (inv_pos.mpr ht).le
  have der {t : ℝ} (ht : 0 < t) :
      HasDerivAt w ((-(t ^ 2)⁻¹) • v) t :=
    ((hasDerivAt_inv ht.ne').smul_const v).const_add a
  have disk {t : ℝ} (ht : r⁻¹ < t) : w t ∈ ball a r ∩ {a}ᶜ := by
    have ht' := hrp.trans ht
    constructor
    · rwa [mem_ball_iff_norm, rad ht', inv_lt_comm₀ ht' hr]
    exact dist_pos.mp (by rw [dist_eq_norm, rad ht']; exact inv_pos.mpr ht')
  have sphereR : w R ∈ sphere a R⁻¹ := mem_sphere_iff_norm.mpr (rad hRp)
  obtain ⟨p, hp⟩ := hM' _ sphereR
  have cont : ContinuousOn (fun t => y (w t)) (Ioi r⁻¹) :=
    fun _ ht => ((hr' (disk ht)).1.comp (der (hrp.trans ht)).continuousAt).continuousWithinAt
  obtain ⟨q, hqR, hq⟩ := continue_on_convex (convex_Ioi _) isOpen_Ioi cont hR p
  suffices ∃ p, ‖f (w u) p‖ ≤ C * u ^ n by rwa [hwu] at this
  refine ⟨q u, power_bound (f := fun t => f (w t) (q t)) ?_ hRp hC
    (by rwa [hqR, hC']) hn _ hu⟩
  intro t ht
  have ht1 := hR.trans_le ht
  have ht0 := hrp.trans ht1
  obtain ⟨d, hd, hd'⟩ := (hr' (disk ht1)).2 (q t)
  refine ⟨_, (hd.scomp _ (der ht0)).congr_of_eventuallyEq ?_, ?_⟩
  · exact (hq _ ht1).mono fun t' ht' => congrArg (f (w t')) ht'
  rw [norm_smul, norm_smul, hv, mul_one, norm_neg, norm_inv, Real.norm_of_nonneg (sq_nonneg t),
    ← mul_assoc, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
  rwa [rad ht0] at hd'

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
