module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.ChartFourier
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Ellipticity criterion in a chart

For a symmetric operator D, we give a flexible set of local axioms sufficient
for detection on a compact set in a chart. The space M consists of localizable
sections with evaluations in a fixed finite-dimensional fiber V, and the
inner product is represented by an integral with smooth sesquilinear density H.
D is a first-order operator, with symbol locally invertible after parameter shift.
We only require the product rule against modulations x ↦ exp(iξx), together
with smooth dependence on parameters and preservation of support.

The main result gives detection for any cutoff operator multiplying sections by
a product of smooth bump functions supported in the compact set. These results
can be combined for a partition of unity.

The predicate for packets is given by waves with smooth amplitudes depending
on normalized frequency parameters. Packet expansion follows by solving the
symbol equation with parameters. To obtain a packet frame, we take amplitudes
independent of the parameters and exploit classical Fourier series on a coordinate
cube (see `ChartFourier`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler

open Set MeasureTheory Filter Topology Module
open scoped ContDiff ComplexConjugate ComplexInnerProductSpace
open Complex (I)

/-- Smooth dependence of solutions of injective linear systems. -/
lemma contDiffOn_linear_solution {E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {s : Set E} (L : E → V →ₗ[ℝ] W)
    (hs : ∀ v, ContDiffOn ℝ ∞ (fun x ↦ L x v) s) (hi : ∀ x ∈ s, Function.Injective (L x))
    {f : E → V} (h : ContDiffOn ℝ ∞ (fun x ↦ L x (f x)) s) :
    ContDiffOn ℝ ∞ f s := by
  intro x hx
  obtain ⟨g', hg⟩ := (L x).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hi x hx))
  let g := g'.toContinuousLinearMap
  let A (y : E) := g.comp (L y).toContinuousLinearMap
  have ha : ContDiffOn ℝ ∞ A s :=
    contDiffOn_clm_apply.mpr fun v ↦ g.contDiff.comp_contDiffOn (hs v)
  have hb : ContDiffOn ℝ ∞ (fun y ↦ A y (f y)) s := g.contDiff.comp_contDiffOn h
  have inv : (A x).IsInvertible :=
    ⟨.refl ℝ V, ContinuousLinearMap.ext (fun v ↦ (LinearMap.congr_fun hg v).symm)⟩
  have hc : ContDiffWithinAt ℝ ∞ (fun y ↦ (A y).inverse) s x :=
    inv.contDiffAt_map_inverse.comp_contDiffWithinAt x (ha x hx)
  have near : ∀ᶠ y in 𝓝[s] x, (A y).IsInvertible :=
    (ha x hx).continuousWithinAt.eventually (ContinuousLinearEquiv.isOpen.mem_nhds inv)
  exact (hc.clm_apply (hb x hx)).congr_of_eventuallyEq
    (near.mono fun y hy ↦ (hy.inverse_apply_eq.mpr rfl).symm)
    (inv.inverse_apply_eq.mpr rfl).symm

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable [FiniteDimensional ℝ V]

local notation "T" => (E →L[ℝ] ℝ) × ℝ

/-- First-order local hypotheses for wave packet detection. -/
structure EllipticChart (D : End ℂ M) (e : E ≃L[ℝ] (ι → ℝ)) (U K : Set E) where
  isOpen : IsOpen U
  compact : IsCompact K
  sub : K ⊆ U
  side : K ⊆ cube e
  eval : E → M →ₗ[ℂ] V
  smooth (s : M) : ContDiffOn ℝ ∞ (fun x ↦ eval x s) U
  /-- Sections supported in K -/
  S : Submodule ℂ M
  outside (s : M) (hs : s ∈ S) (x : E) (hx : x ∈ U) (h : x ∉ K) : eval x s = 0
  preserve (s : M) (hs : s ∈ S) : D s ∈ S
  localize (f : E → V) (hf : ContDiffOn ℝ ∞ f U)
    (hz : ∀ x ∈ U, x ∉ K → f x = 0) :
    ∃ s ∈ S, ∀ x ∈ U, eval x s = f x
  /-- Sesquilinear density -/
  H : E → V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  smooth_H : ContDiffOn ℝ ∞ (fun p : E × V × V ↦ H p.1 p.2.1 p.2.2) (U ×ˢ univ)
  nondeg (x : E) (hx : x ∈ U) (v : V) : H x v v = 0 → v = 0
  pairing (s y : M) (hs : s ∈ S) :
    ⟪s, y⟫ = ∫ x in K, H x (eval x s) (eval x y) ∂(coordMeasure e)
  smooth_D (s : (T) → M)
    (h : ContDiffOn ℝ ∞ (fun p ↦ eval p.1 (s p.2)) (U ×ˢ {t | t ≠ 0})) :
    ContDiffOn ℝ ∞ (fun p ↦ eval p.1 (D (s p.2))) (U ×ˢ {t | t ≠ 0})
  /-- Symbol, including the i -/
  σ : E → (E →L[ℝ] ℝ) → End ℂ V
  homog (x : E) (hx : x ∈ U) (c : ℝ) (ξ : E →L[ℝ] ℝ) :
    σ x (c • ξ) = (c : ℂ) • σ x ξ
  smooth_sym (v : V) :
    ContDiffOn ℝ ∞ (fun p ↦ σ p.1 p.2 v) (U ×ˢ univ)
  phase (ξ : E →L[ℝ] ℝ) (s y : M) (hy : ∀ x ∈ U, eval x y = wave ξ x • eval x s)
    (x : E) (hx : x ∈ U) :
    eval x (D y) = wave ξ x • (σ x ξ (eval x s) + eval x (D s))
  elliptic (x : E) (hx : x ∈ U) (t : T) (ht : t ≠ 0) (v : V) :
    σ x t.1 v + (I * t.2) • v = 0 → v = 0

namespace EllipticChart
variable {V}
variable {D : End ℂ M} {e : E ≃L[ℝ] (ι → ℝ)} {U K : Set E}

-- Throughout, retain finite-dimensionality and Borel instances for uniformity.


variable (C : EllipticChart V D e U K)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ V] [FiniteDimensional ℝ V] in
lemma eq_zero {s : M} (hs : s ∈ C.S) (h : ∀ x ∈ K, C.eval x s = 0) : s = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [C.pairing _ _ hs, setIntegral_congr_fun C.compact.measurableSet
    (g := fun _ ↦ 0) (fun x hx ↦ by rw [h x hx, map_zero])]
  exact integral_zero _ _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ V] [FiniteDimensional ℝ V] in
lemma unique {s t : M} (hs : s ∈ C.S) (ht : t ∈ C.S)
    (h : ∀ x ∈ U, C.eval x s = C.eval x t) : s = t :=
  sub_eq_zero.mp (C.eq_zero (C.S.sub_mem hs ht)
    fun x hx ↦ by rw [map_sub, h x (C.sub hx), sub_self])

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ V] [FiniteDimensional ℝ V] in
lemma norm_from_density {s : M} (hs : s ∈ C.S)
    {B : ℝ} (h : ∀ x ∈ K, ‖C.H x (C.eval x s) (C.eval x s)‖ ≤ B) :
    ‖s‖ ^ 2 ≤ B * (coordMeasure e).real K := by
  have hz : ‖⟪s, s⟫‖ = ‖s‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  rw [← hz, C.pairing _ _ hs]
  exact norm_setIntegral_le_of_norm_le_const C.compact.measure_lt_top h

omit [FiniteDimensional ℝ E] [BorelSpace E] [FiniteDimensional ℂ V] [FiniteDimensional ℝ V] in
lemma H_section (a y : M) :
    ContDiffOn ℝ ∞ (fun x ↦ C.H x (C.eval x a) (C.eval x y)) U :=
  C.smooth_H.comp (contDiffOn_id.prodMk ((C.smooth a).prodMk (C.smooth y)))
    (fun _ h ↦ ⟨h, mem_univ _⟩)

omit [FiniteDimensional ℝ E] [BorelSpace E] [FiniteDimensional ℂ V] [FiniteDimensional ℝ V] in
lemma density_smul (x : E) (v : V) (c : ℂ) :
    ‖C.H x (c • v) (c • v)‖ = ‖c‖ ^ 2 * ‖C.H x v v‖ := by
  rw [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, norm_smul, norm_smul,
    Complex.norm_conj, sq, mul_assoc]

omit [FiniteDimensional ℝ E] [BorelSpace E] [FiniteDimensional ℂ V] [FiniteDimensional ℝ V] in
lemma mul_section (a : M) (ha : a ∈ C.S) (p : E → ℂ) (hp : ContDiffOn ℝ ∞ p U) :
    ∃ s ∈ C.S, ∀ x ∈ U, C.eval x s = p x • C.eval x a :=
  C.localize _ (hp.smul (C.smooth a)) fun x hx hn ↦ by rw [C.outside a ha x hx hn, smul_zero]

/-! ### Smooth solution of symbol equation -/

local notation "R" => Set.prod U (Set.ofPred fun t : (T) ↦ t ≠ 0)

def SmoothFam (a : (T) → M) : Prop :=
  (∀ t, a t ∈ C.S) ∧ ContDiffOn ℝ ∞ (fun p ↦ C.eval p.1 (a p.2)) R

omit [FiniteDimensional ℝ E] [BorelSpace E] [FiniteDimensional ℂ V] in
private lemma solve_symbol (a : (T) → M) (ha : C.SmoothFam a) :
    ∃ b, C.SmoothFam b ∧ ∀ t : T, t ≠ 0 → ∀ x ∈ U,
      C.σ x t.1 (C.eval x (b t)) + (I * t.2) • C.eval x (b t) = C.eval x (a t) := by
  let L (p : E × (T)) : End ℝ V :=
    (C.σ p.1 p.2.1 + (I * p.2.2) • 1).restrictScalars ℝ
  have hs (v : V) : ContDiffOn ℝ ∞ (fun p ↦ L p v) R := by
    change ContDiffOn ℝ ∞ (fun p ↦ C.σ p.1 p.2.1 v + (I * Complex.ofRealCLM p.2.2) • v) R
    refine ContDiffOn.add ?_ (by fun_prop)
    exact (C.smooth_sym v).comp (contDiffOn_fst.prodMk contDiffOn_snd.fst)
      (fun _ h ↦ ⟨h.1, mem_univ _⟩)
  have hi : ∀ p ∈ R, Function.Injective (L p) :=
    fun _ h ↦ (injective_iff_map_eq_zero _).mpr <| C.elliptic _ h.1 _ h.2
  have exB : ∀ p ∈ R, ∃ v, L p v = C.eval p.1 (a p.2) :=
    fun p hp ↦ LinearMap.surjective_of_injective (hi p hp) _
  choose! B hB using exB
  have hBs : ContDiffOn ℝ ∞ B R :=
    contDiffOn_linear_solution L hs hi (ha.2.congr hB)
  have ex (t : T) : ∃ s ∈ C.S, t ≠ 0 → ∀ x ∈ U, C.eval x s = B (x,t) := by
    by_cases ht : t ≠ 0
    · have sm : ContDiffOn ℝ ∞ (fun x ↦ B (x,t)) U :=
        hBs.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ h ↦ ⟨h, ht⟩)
      have hz (x : E) (hx : x ∈ U) (hn : x ∉ K) : B (x,t) = 0 := by
        apply hi (x,t) ⟨hx, ht⟩
        rw [hB (x,t) ⟨hx, ht⟩, map_zero]
        exact C.outside _ (ha.1 t) x hx hn
      obtain ⟨s, h, h'⟩ := C.localize _ sm hz
      exact ⟨s, h, fun _ ↦ h'⟩
    · exact ⟨0, C.S.zero_mem, fun h ↦ (ht h).elim⟩
  choose b hb hb' using ex
  refine ⟨b, ⟨hb, hBs.congr (fun _ h ↦ hb' _ h.2 _ h.1)⟩, fun t ht x hx ↦ ?_⟩
  rw [hb' _ ht x hx]
  exact hB (x,t) ⟨hx, ht⟩

/-! ### Packet class -/

def direction (e : E ≃L[ℝ] (ι → ℝ)) (k : ι → ℤ) : (T) :=
  (weight e k)⁻¹ • (freq e k, (1 : ℝ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma norm_direction (k : ι → ℤ) : ‖direction e k‖ = 1 := by
  rw [direction, norm_smul, Real.norm_of_nonneg (inv_nonneg_of_nonneg (weight_pos e k).le)]
  exact inv_mul_cancel₀ (weight_pos e k).ne'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma weight_direction (k : ι → ℤ) :
    weight e k • direction e k = (freq e k, (1 : ℝ)) := by
  rw [direction, smul_smul, mul_inv_cancel₀ (weight_pos e k).ne', one_smul]

def Packet (s : (ι → ℤ) → M) : Prop :=
  (∀ k, s k ∈ C.S) ∧ ∃ a, C.SmoothFam a ∧ ∀ k, ∀ x ∈ U,
    C.eval x (s k) = wave (freq e k) x • C.eval x (a (direction e k))

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ V] in
lemma bounded (s : (ι → ℤ) → M) (hs : C.Packet s) :
    ∃ B, ∀ k, ‖s k‖ ≤ B := by
  obtain ⟨h, a, ha, he⟩ := hs
  let H (p : E × (T)) := C.H p.1 (C.eval p.1 (a p.2)) (C.eval p.1 (a p.2))
  have sm : ContDiffOn ℝ ∞ H R :=
    C.smooth_H.comp (contDiffOn_fst.prodMk (ha.2.prodMk ha.2))
      (fun _ h ↦ ⟨h.1, mem_univ _⟩)
  have ss : K ×ˢ Metric.sphere 0 1 ⊆ R := by
    refine fun p hp ↦ ⟨C.sub hp.1, fun hh ↦ ?_⟩
    simpa [hh] using hp.2
  obtain ⟨B, hB⟩ := (C.compact.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn
    (sm.continuousOn.mono ss)
  refine ⟨Real.sqrt (B * (coordMeasure e).real K), fun k ↦ Real.le_sqrt_of_sq_le ?_⟩
  refine C.norm_from_density (h k) (fun x hx ↦ ?_)
  rw [he k x (C.sub hx), C.density_smul, norm_wave, one_pow, one_mul]
  exact hB (x, direction e k) ⟨hx, Metric.mem_sphere.mpr (by rw [dist_zero_right, norm_direction])⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [FiniteDimensional ℂ V] [FiniteDimensional ℝ V] in
lemma packet_modulating {a : (T) → M} (ha : C.SmoothFam a) :
    ∃ s, C.Packet s ∧ ∀ k, ∀ x ∈ U,
      C.eval x (s k) = wave (freq e k) x • C.eval x (a (direction e k)) := by
  choose s hs he using fun k ↦ C.mul_section _ (ha.1 (direction e k)) _
    (contDiff_wave (freq e k)).contDiffOn
  exact ⟨s, ⟨hs, a, ha, he⟩, he⟩

omit [FiniteDimensional ℂ V] in
lemma test : PacketTest D (weight e) C.Packet where
  pos := weight_pos e
  summable := summable_weight_inv e
  bounded := C.bounded
  expand s hs := by
    obtain ⟨hs, a, ha, he⟩ := hs
    obtain ⟨b, hb, hb'⟩ := C.solve_symbol a ha
    have hc : C.SmoothFam (fun u ↦ I • b u - D (b u)) := by
      refine ⟨fun u ↦ C.S.sub_mem (C.S.smul_mem _ (hb.1 u)) (C.preserve _ (hb.1 u)), ?_⟩
      simp only [map_sub, map_smul]
      exact (contDiffOn_const.smul hb.2).sub (C.smooth_D _ hb.2)
    obtain ⟨t, ht, ht'⟩ := C.packet_modulating hb
    obtain ⟨r, hr, hr'⟩ := C.packet_modulating hc
    refine ⟨t, r, ht, hr, fun k ↦ C.unique (C.S.smul_mem _ (hs k))
      (C.S.add_mem (C.preserve _ (ht.1 k)) (hr.1 k)) (fun x hx ↦ ?_)⟩
    let u := direction e k
    let w := weight e k
    have hu : u ≠ 0 := norm_ne_zero_iff.mp ((norm_direction k).trans_ne one_ne_zero)
    have hv : w • u.1 = freq e k := congrArg Prod.fst (weight_direction k)
    have hw : w * u.2 = 1 := congrArg Prod.snd (weight_direction k)
    have hw' : (w : ℂ) * (I * u.2) = I := by
      rw [mul_left_comm, ← Complex.ofReal_mul, hw, Complex.ofReal_one, mul_one]
    have hx' : (w : ℂ) • C.eval x (a u) =
        C.σ x (freq e k) (C.eval x (b u)) + I • C.eval x (b u) := by
      rw [← hb' u hu x hx, smul_add, smul_smul, hw', ← hv, C.homog _ hx, LinearMap.smul_apply]
    rw [map_smul, map_add, he k x hx, C.phase _ _ _ (ht' k) x hx, hr' k x hx, map_sub,
      map_smul, ← smul_add, smul_comm (weight e k : ℂ), hx']
    congr 1
    abel

/-! ### Fourier packets -/

omit [FiniteDimensional ℝ E] [BorelSpace E] [FiniteDimensional ℂ V] [FiniteDimensional ℝ V] in
lemma packet_const (y : M) (hy : y ∈ C.S) :
    ∃ s, C.Packet s ∧ ∀ k, ∀ x ∈ U,
      C.eval x (s k) = wave (freq e k) x • C.eval x y := by
  exact C.packet_modulating (a := fun _ ↦ y)
    ⟨fun _ ↦ hy, (C.smooth y).comp contDiffOn_fst (fun _ h ↦ h.1)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ V] [FiniteDimensional ℝ V] in
lemma synth (y : M) (hy : y ∈ C.S) (s : (ι → ℤ) → M) (hs : ∀ k, s k ∈ C.S)
    (he : ∀ k, ∀ x ∈ U, C.eval x (s k) = wave (freq e k) x • C.eval x y)
    (a : (ι → ℤ) → ℂ) (ha : Rapid (weight e) a) :
    ∃ z ∈ C.S, (∀ x ∈ U, C.eval x z = series e a x • C.eval x y) ∧
      HasSum (fun k ↦ a k • s k) z := by
  obtain ⟨z, hz, ez⟩ := C.mul_section y hy _ (contDiff_series e ha).contDiffOn
  refine ⟨z, hz, ez, Metric.tendsto_nhds.mpr (fun ε hε ↦ ?_)⟩
  obtain ⟨B, hb⟩ := C.compact.exists_bound_of_continuousOn ((C.H_section y y).mono C.sub).continuousOn
  let m := (coordMeasure e).real K
  have near : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ^ 2 * B * m < ε ^ 2 := by
    have cont : Continuous (fun δ : ℝ ↦ δ ^ 2 * B * m) := by fun_prop
    exact (cont.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (eventually_lt_nhds (show (0:ℝ)^2 * B * m < ε^2 from by simpa using sq_pos_of_pos hε))
  obtain ⟨δ, bd, pos⟩ := (near.and self_mem_nhdsWithin).exists
  filter_upwards [Metric.tendstoUniformly_iff.mp (tendstoUniformly_series e ha) δ pos] with t ht
  rw [dist_comm, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le <| lt_of_le_of_lt ?_ bd
  have st := C.S.sub_mem hz (C.S.sum_mem (t := t) (fun k _ ↦ C.S.smul_mem (a k) (hs k)))
  refine C.norm_from_density st (fun x hx ↦ ?_)
  have hx' := C.sub hx
  have ev : C.eval x (∑ k ∈ t, a k • s k) =
      (∑ k ∈ t, a k * wave (freq e k) x) • C.eval x y := by
    rw [map_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, he k x hx', smul_smul]
  rw [map_sub, ez x hx', ev, ← sub_smul, density_smul, ← dist_eq_norm]
  exact mul_le_mul (pow_le_pow_left₀ dist_nonneg (ht x).le 2) (hb x hx)
    (norm_nonneg _) (sq_nonneg _)

omit [FiniteDimensional ℂ V] in
lemma rank_one (hD : LinearMap.IsSymmetric D) (a b : M) (ha : a ∈ C.S) (hb : b ∈ C.S) :
    ∃ A, Detection D A ∧ (∀ y, A y ∈ C.S) ∧ ∀ y, ∀ x ∈ K,
      C.eval x (A y) = C.H x (C.eval x a) (C.eval x y) • C.eval x b := by
  obtain ⟨p, hp, ep⟩ := C.packet_const a ha
  obtain ⟨q, hq, eq⟩ := C.packet_const b hb
  have hr (y : M) := C.test.rapid_inner hD hp y
  choose A hA eA rA using fun y ↦ C.synth b hb q hq.1 eq _ (hr y)
  refine ⟨A, C.test.detection hD A hp hq rA ?_, hA, ?_⟩
  · intro c hc
    obtain ⟨z, _, _, h⟩ := C.synth a ha p hp.1 ep c hc
    exact h.summable
  intro y x hx
  rw [eA y x (C.sub hx)]
  congr 1
  refine series_reconstruct e C.isOpen C.compact C.sub C.side _
    (C.H_section a y).continuousOn ?_ _ (hr y).summable_norm.of_norm ?_ x hx
  · intro z hz hn
    rw [C.outside a ha z hz hn, map_zero]
    rfl
  intro k
  rw [C.pairing _ _ (hp.1 k)]
  exact setIntegral_congr_fun C.compact.measurableSet fun z hz ↦ by
    rw [ep k z (C.sub hz), LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]

/-! ### Local detection -/

/-- Detection for a test operator multiplying by a product of cutoffs. -/
theorem detection (hD : LinearMap.IsSymmetric D) (A : M → M)
    (p q : E → ℂ)
    (hp : ContDiffOn ℝ ∞ p U) (hq : ContDiffOn ℝ ∞ q U)
    (outside : ∀ x ∈ U, x ∉ K → p x = 0 ∧ q x = 0)
    (supp : ∀ y, A y ∈ C.S)
    (eq : ∀ y, ∀ x ∈ K, C.eval x (A y) = (conj (p x) * q x) • C.eval x y) :
    Detection D A := by
  let b := Module.finBasis ℂ V
  let L (x : E) : End ℂ V := ∑ i, (C.H x (b i)).smulRight (b i)
  have formula (x : E) (v : V) : L x v = ∑ i, C.H x (b i) v • b i := by
    unfold L
    rw [LinearMap.sum_apply]
    rfl
  have sm (v : V) : ContDiffOn ℝ ∞ (fun x ↦ L x v) U := by
    simp_rw [formula]
    refine ContDiffOn.sum fun i _ ↦ ContDiffOn.smul ?_ contDiffOn_const
    exact C.smooth_H.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk contDiffOn_const))
      (fun _ h ↦ ⟨h, mem_univ _⟩)
  have inj (x : E) (hx : x ∈ U) : Function.Injective (L x) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [formula] at hv
    have hi (i) : C.H x (b i) v = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hv i
    have all (z : V) : C.H x z v = 0 := by
      rw [← b.sum_repr z, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, hi, smul_zero]
    exact C.nondeg x hx v (all v)
  choose a ha ea using fun i ↦
    C.localize (fun x ↦ p x • b i) (hp.smul contDiffOn_const)
      (fun x hx hn ↦ by rw [(outside x hx hn).1, zero_smul])
  have ex i : ∃ z ∈ C.S, ∀ x ∈ U, L x (C.eval x z) = q x • b i := by
    choose! f hf using fun x hx ↦ LinearMap.surjective_of_injective (inj x hx) (q x • b i)
    have sf : ContDiffOn ℝ ∞ f U :=
      contDiffOn_linear_solution (fun x ↦ (L x).restrictScalars ℝ) sm inj
        ((hq.smul contDiffOn_const).congr hf)
    have zf (x : E) (hx : x ∈ U) (hn : x ∉ K) : f x = 0 := by
      apply inj x hx
      rw [hf x hx, (outside x hx hn).2, zero_smul, map_zero]
    obtain ⟨z, hz, ez⟩ := C.localize _ sf zf
    exact ⟨z, hz, fun x hx ↦ by rw [ez x hx, hf x hx]⟩
  choose z hz ez using ex
  choose B det sp ev using fun i ↦ C.rank_one hD (a i) (z i) (ha i) (hz i)
  suffices A = fun y ↦ ∑ i, B i y by rw [this]; exact Detection.sum _ B det
  funext y
  apply sub_eq_zero.mp
  refine C.eq_zero (C.S.sub_mem (supp y) (C.S.sum_mem (fun i _ ↦ sp i y))) (fun x hx ↦ ?_)
  rw [map_sub, eq y x hx, map_sum, sub_eq_zero]
  apply inj x (C.sub hx)
  rw [map_sum, map_smul, formula, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [ev i y x hx, map_smul, ez i x (C.sub hx), ea i x (C.sub hx),
    LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_smul, smul_smul, mul_right_comm]

end EllipticChart
end OAI.NumberTheory.Transcendence.Analytic.Kahler
