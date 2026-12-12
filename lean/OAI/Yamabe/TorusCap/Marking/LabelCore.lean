module

public import OAI.Yamabe.TorusCap.Marking.LabelCoreData
public import OAI.Yamabe.Monopole.TorusCentralizers
public import OAI.Yamabe.TorusCap.Chambers.Labels
import OAI.Yamabe.Monopole.GaugeCoverTopology

/-!
Separation of lifted core conjugacy classes and the allowed shifts of lifted holonomy in
each marking region.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.TorusCap.Marking.Label

open Yamabe.Monopole Filter Topology
open scoped Quaternion

/-! ## Sp(1) averaging lemma -/

private def term (x y : Sp1) (j : ℕ) : ℍ := ((y ^ j * (x ^ j)⁻¹ : Sp1) : ℍ)

/-- Sum to average a would-be intertwiner (starting with 1). -/
private def avg (p : ℕ) (x y : Sp1) : ℍ :=
  ∑ j ∈ Finset.range p, term x y j

private theorem intertwine {p : ℕ} {x y : Sp1} (h : x ^ p = y ^ p) :
    avg p x y * (x : ℍ) = (y : ℍ) * avg p x y := by
  apply Eq.symm
  apply sub_eq_zero.mp
  unfold avg
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ j ∈ Finset.range p,
        (term x y (j + 1) * (x : ℍ) - term x y j * (x : ℍ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          unfold term
          rw [← Sp1.coe_mul, ← Sp1.coe_mul,
            pow_succ' y, pow_succ' x, mul_inv_rev]
          simp only [mul_assoc, inv_mul_cancel, mul_one]
    _ = term x y p * (x : ℍ) - term x y 0 * (x : ℍ) :=
        Finset.sum_range_sub (fun j => term x y j * (x : ℍ)) _
    _ = 0 := by rw [term, term, h, mul_inv_cancel, pow_zero, pow_zero, mul_inv_cancel, sub_self]

/-- Equal powers and close imply conjugate in Sp(1). -/
theorem sp_close_isConj (p : ℕ) (hp : 0 < p) :
    ∃ δ > (0 : ℝ), ∀ x y : Sp1, dist x y < δ → x ^ p = y ^ p → IsConj x y := by
  -- The averaging sum, nonzero on the diagonal, remains nonzero when close.
  have h : UniformContinuous (fun z : Sp1 × Sp1 => avg p z.1 z.2) := by
    apply CompactSpace.uniformContinuous_of_continuous
    unfold avg term
    fun_prop
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp h ‖(p : ℍ)‖ (norm_pos_iff.mpr (by
    intro h0
    have := congrArg (fun q : ℍ => q.re) h0
    exact hp.ne' (by simpa using this)))
  refine ⟨δ, hδ, fun x y hxy e => ?_⟩
  have hn : avg p x y ≠ 0 := by
    intro bad
    have near : dist (avg p x x) (avg p x y) < ‖(p : ℍ)‖ :=
      h (a := (x, x)) (b := (x, y)) (by rwa [dist_prod_same_left])
    have eq : avg p x x = (p : ℍ) := by
      simp only [avg, term, mul_inv_cancel, Sp1.coe_one, Finset.sum_const,
        Finset.card_range, nsmul_one]
    rw [eq, bad, dist_zero_right] at near
    exact lt_irrefl _ near
  have hn' := norm_pos_iff.mpr hn
  apply isConj_iff.mpr
  refine ⟨Sp1.mk (‖avg p x y‖⁻¹ • avg p x y) ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn'.le), inv_mul_cancel₀ hn'.ne']
  · rw [mul_inv_eq_iff_eq_mul]
    apply Sp1.ext
    rw [Sp1.coe_mul, Sp1.coe_mul, Sp1.coe_mk, smul_mul_assoc, intertwine e, mul_smul_comm]

/-! ## Metric group lemmas -/

section Group

variable {G : Type*} [Group G] {x y z : G}

theorem conj_eq (h : IsConj x y) (hy : ∀ g, Commute y g) : x = y := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h.symm
  rw [← (hy g).eq, mul_inv_cancel_right]

theorem isConj_mul_left (h : IsConj x y) (hz : ∀ g, Commute z g) :
    IsConj (z * x) (z * y) := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨g, ?_⟩
  rw [← mul_assoc g, ← (hz g).eq]
  simp only [mul_assoc]

theorem conj_prod {x y : G × G} :
    IsConj x y ↔ IsConj x.1 y.1 ∧ IsConj x.2 y.2 := by
  constructor
  · exact fun h => ⟨(MonoidHom.fst G G).map_isConj h, (MonoidHom.snd G G).map_isConj h⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨g₁, h₁⟩ := isConj_iff.mp h₁
    obtain ⟨g₂, h₂⟩ := isConj_iff.mp h₂
    exact isConj_iff.mpr ⟨(g₁, g₂), Prod.ext h₁ h₂⟩

variable [MetricSpace G] {r s : ℝ}

/-- Close to a conjugacy class. For bi-invariant metrics this is closeness
of classes; we'll often rewrite a marking as such a predicate. -/
@[expose] def Near (r : ℝ) (x y : G) : Prop :=
  ∃ a, IsConj a y ∧ dist x a < r

theorem Near.of_dist (h : dist x y < r) : Near r x y := ⟨y, .refl _, h⟩

theorem Near.of_conj (h : IsConj x y) (hr : 0 < r) : Near r x y :=
  ⟨x, h, by rwa [dist_self]⟩

theorem Near.eventually (h : Near r x y) : ∀ᶠ t in 𝓝 x, Near r t y := by
  obtain ⟨a, ha, hd⟩ := h
  exact mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hd))
    fun _ h' => ⟨a, ha, h'⟩

theorem Near.right (h : Near r x y) (e : IsConj y z) : Near r x z := by
  obtain ⟨a, ha, hd⟩ := h
  exact ⟨a, ha.trans e, hd⟩

variable [IsIsometricSMul G G]

theorem Near.near_mul_left (h : Near r x y) (hz : ∀ g, Commute z g) :
    Near r (z * x) (z * y) := by
  obtain ⟨a, ha, hd⟩ := h
  exact ⟨_, isConj_mul_left ha hz, by rwa [dist_mul_left]⟩

variable [IsIsometricSMul Gᵐᵒᵖ G]

theorem Near.symm (h : Near r x y) : Near r y x := by
  obtain ⟨a, ha, hd⟩ := h
  obtain ⟨g, rfl⟩ := isConj_iff.mp ha
  refine ⟨g * x * g⁻¹, (isConj_iff.mpr ⟨g, rfl⟩).symm, ?_⟩
  rwa [dist_mul_right, dist_mul_left, dist_comm]

theorem Near.left (h : Near r x y) (e : IsConj x z) : Near r z y :=
  (h.symm.right e).symm

theorem Near.trans (h : Near r x y) (h' : Near s y z) : Near (r + s) x z := by
  obtain ⟨a, ha, hd⟩ := h
  obtain ⟨b, hb, hd'⟩ := h'.left ha.symm
  exact ⟨b, hb, (dist_triangle _ a _).trans_lt (add_lt_add hd hd')⟩

theorem dist_conj_center (h : IsConj x y) (hz : ∀ g, Commute z g) :
    dist x z = dist y z := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  have he : g * z * g⁻¹ = z := by rw [← (hz g).eq, mul_inv_cancel_right]
  conv_rhs => arg 2; rw [← he]
  rw [dist_mul_right, dist_mul_left]

theorem dist_power_le (x y : G) (n : ℕ) :
    dist (x ^ n) (y ^ n) ≤ n * dist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    refine (dist_triangle _ (y ^ n * x) _).trans ?_
    rw [dist_mul_left, dist_mul_right]
    exact add_le_add_left ih _

omit [IsIsometricSMul G G] in
/-- For a homomorphism with identity isolated in kernel,
small distance and projecting equal implies equal (uniform in the points). -/
theorem eq_of_close_and_map {H : Type*} [Group H] (f : G →* H)
    (hf : ∀ᶠ x in 𝓝 (1 : G), f x = 1 → x = 1) :
    ∃ r > (0 : ℝ), ∀ x y : G, dist x y < r → f x = f y → x = y := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hf
  refine ⟨r, hr, fun x y hxy he => ?_⟩
  apply mul_inv_eq_one.mp
  apply h
  · rw [Metric.mem_ball]
    rwa [← mul_inv_cancel y, dist_mul_right]
  · rw [map_mul, map_inv, he, mul_inv_cancel]

end Group

/-- On a compact space, an open containing a fiber contains all nearby fibers. -/
theorem exists_buffer {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetricSpace Y] {U : Set X} (hU : IsOpen U) (f : X → Y) (hf : Continuous f)
    (y : Y) (h : ∀ x, f x = y → x ∈ U) :
    ∃ δ > (0 : ℝ), ∀ x, dist (f x) y ≤ δ → x ∈ U := by
  have ho := (hU.isClosed_compl.isCompact.image hf).isClosed.isOpen_compl
  have hy : y ∈ (f '' Uᶜ)ᶜ := by
    rintro ⟨x, hx, he⟩
    exact hx (h x he)
  obtain ⟨δ, hδ, hsub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hy)
  refine ⟨δ, hδ, fun x hd => ?_⟩
  by_contra hx
  exact hsub hd ⟨x, hx, rfl⟩

/-! ## Separation -/

theorem coverProjection_cover : IsCoveringMap coverProjection :=
  UniversalGaugeCover.cover0.covering

theorem coverProjection_surjective : Function.Surjective coverProjection :=
  UniversalGaugeCover.cover0.surjective

/-- Lifts of central elements are central. -/
theorem central {x : UniversalGaugeCover} (hx : ∀ g, Commute (coverProjection x) g)
    (y : UniversalGaugeCover) :
    Commute x y := by
  have h : (fun a => x * a) = fun a => a * x := by
    apply coverProjection_cover.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 1 (by simp)
    funext a
    simp only [Function.comp_apply, map_mul]
    exact hx _
  exact congrFun h y

theorem pairProjection_surjective : Function.Surjective pairProjection :=
  coverProjection_surjective.prodMap coverProjection_surjective

theorem pairProjection_open : IsOpenMap pairProjection :=
  coverProjection_cover.isOpenMap.prodMap coverProjection_cover.isOpenMap

theorem pairProjection_continuous : Continuous pairProjection :=
  coverProjection_cover.continuous.prodMap coverProjection_cover.continuous

theorem kernel_central {w : LiftedPair} (hw : pairProjection w = 1) (x : LiftedPair) :
    Commute w x := by
  have h₁ : coverProjection w.1 = 1 := congrArg Prod.fst hw
  have h₂ : coverProjection w.2 = 1 := congrArg Prod.snd hw
  exact Prod.ext (central (by simp [h₁]) x.1).eq
    (central (by simp [h₂]) x.2).eq

theorem slope_pos (p : Slope) : 0 < p.multiplicity := by
  cases p <;> simp only [Slope.multiplicity] <;> omega

theorem isConj_univ {x y : UniversalGaugeCover}
    (h : ∀ i, IsConj (UniversalGaugeCover.pr i x) (UniversalGaugeCover.pr i y))
    (hl : x.last = y.last) : IsConj x y := by
  choose f hf using fun i => isConj_iff.mp (h i)
  apply isConj_iff.mpr
  refine ⟨UniversalGaugeCover.mk f 0, ?_⟩
  apply UniversalGaugeCover.ext
  · intro i; simpa using hf i
  · simpa using hl

/-- The chosen separation radius works. For nearby lifts satisfying the
core condition, second coordinates are equal by uniform local injectivity.
First coordinates have powers equal by the same argument; hence they are
conjugate by the averaging lemma on Sp(1), together with equality of their
last (ℝ) coordinates. -/
theorem separationRadius_spec (p : Slope) :
    0 < separationRadius p ∧ ∀ x y : LiftedPair, CoreHolonomy p (pairProjection x) → CoreHolonomy p (pairProjection y) →
      dist x y < 4 * separationRadius p → IsConj x y := by
  suffices ∃ r : ℝ, 0 < r ∧ ∀ x y : LiftedPair,
      CoreHolonomy p (pairProjection x) → CoreHolonomy p (pairProjection y) → dist x y < 4 * r → IsConj x y from
    Classical.epsilon_spec this
  have hp := slope_pos p
  obtain ⟨δ, hδ, hsp⟩ := sp_close_isConj p.multiplicity hp
  have hi : ∀ᶠ x in 𝓝 (1 : UniversalGaugeCover), coverProjection x = 1 → x = 1 := by
    obtain ⟨s, hopen, h₁, hinj⟩ := coverProjection_cover.isLocalHomeomorph.isLocallyInjective 1
    filter_upwards [hopen.mem_nhds h₁] with x hx e
    exact hinj hx h₁ (e.trans (map_one coverProjection).symm)
  obtain ⟨r, hr, heq⟩ := eq_of_close_and_map coverProjection hi
  refine ⟨min (min r δ) (r / p.multiplicity) / 4, by positivity, ?_⟩
  intro x y hx hy hd
  rw [mul_div_cancel₀ _ (by norm_num), Prod.dist_eq] at hd
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hd

  have e₂ : x.2 = y.2 := heq _ _
    ((lt_min_iff.mp (lt_min_iff.mp h₂).1).1)
    (hx.2.trans hy.2.symm)
  refine conj_prod.mpr ⟨?_, e₂ ▸ IsConj.refl _⟩
  have ep : x.1 ^ p.multiplicity = y.1 ^ p.multiplicity := by
    apply heq
    · apply lt_of_le_of_lt (dist_power_le ..)
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity : (0 : ℝ) < p.multiplicity)).mp (lt_min_iff.mp h₁).2
    · rw [map_pow, map_pow]
      exact hx.1.trans hy.1.symm
  apply isConj_univ
  · intro i
    apply hsp
    · exact lt_of_le_of_lt (UniversalGaugeCover.dist_pr_le ..)
        ((lt_min_iff.mp (lt_min_iff.mp h₁).1).2)
    · rw [← map_pow, ← map_pow, ep]
  · have hl := congrArg UniversalGaugeCover.last ep
    rw [UniversalGaugeCover.last_pow, UniversalGaugeCover.last_pow, nsmul_eq_mul, nsmul_eq_mul] at hl
    exact mul_left_cancel₀ (by positivity : (p.multiplicity : ℝ) ≠ 0) hl

theorem separationRadius_pos (p : Slope) : 0 < separationRadius p := (separationRadius_spec p).1

theorem core_of_conj {p : Slope} {x y : GaugeGroup × GaugeGroup} (hy : CoreHolonomy p y)
    (h : IsConj x y) : CoreHolonomy p x := by
  obtain ⟨h₁, h₂⟩ := conj_prod.mp h
  have H := h₁.pow p.multiplicity
  rw [hy.1] at H
  refine ⟨conj_eq H (fun g => (GaugeGroup.commute_z g).symm), ?_⟩
  rw [hy.2] at h₂
  exact isConj_one_left.mp h₂

/-- Two sep-close classes to the same point must coincide. -/
theorem near_unique {p : Slope} {a x y : LiftedPair} (hx : CoreHolonomy p (pairProjection x))
    (hy : CoreHolonomy p (pairProjection y)) (nx : Near (separationRadius p) a x) (ny : Near (separationRadius p) a y) :
    IsConj x y := by
  obtain ⟨z, hz, hd⟩ := nx.symm.trans ny
  apply IsConj.trans _ hz
  apply (separationRadius_spec p).2 x z hx (core_of_conj hy (pairProjection.map_isConj hz))
  exact hd.trans (by linarith [separationRadius_pos p])

theorem near_of_window {p : Slope} {a : LiftedPair} (h : pairProjection a ∈ window p) :
    ∃ y, CoreHolonomy p (pairProjection y) ∧ Near (separationRadius p) a y := by
  obtain ⟨x, ⟨y, hy, hd⟩, he⟩ := h
  refine ⟨a * x⁻¹ * y, ?_, Near.of_dist ?_⟩
  · rw [map_mul, map_mul, map_inv, he, mul_inv_cancel, one_mul]
    exact hy
  · rw [← dist_mul_left (a * x⁻¹)] at hd
    rwa [mul_assoc a, inv_mul_cancel, mul_one] at hd

theorem isOpen_window (p : Slope) : IsOpen (window p) := by
  apply pairProjection_open
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨y, hy, hd⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hd)]
    with z hz using ⟨y, hy, hz⟩

theorem mem_window_of_core {p : Slope} {x : GaugeGroup × GaugeGroup} (hx : CoreHolonomy p x) :
    x ∈ window p := by
  obtain ⟨a, rfl⟩ := pairProjection_surjective x
  exact ⟨a, ⟨a, hx, by rw [dist_self]; exact separationRadius_pos p⟩, rfl⟩

theorem core_mem_window {p : Slope} {x : GaugeGroup} (hx : x ^ p.multiplicity = GaugeGroup.z) :
    (x, 1) ∈ window p :=
  mem_window_of_core ⟨hx, rfl⟩

theorem window_buffer (p : Slope) :
    ∃ δ > (0 : ℝ), ∀ (x : GaugeGroup × GaugeGroup),
      dist (x.1 ^ p.multiplicity) GaugeGroup.z ≤ δ → dist x.2 1 ≤ δ → x ∈ window p := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_buffer (isOpen_window p) (fun x => (x.1 ^ p.multiplicity, x.2))
      (by fun_prop) (GaugeGroup.z, 1)
      (fun _ e => mem_window_of_core ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)
  refine ⟨δ, hδ, fun x h1 h2 => h x ?_⟩
  rw [Prod.dist_eq]
  exact max_le h1 h2

/-! ## TorusAngles and permits -/

theorem coverProjection_liftedExponential (t : TorusAngles) :
    coverProjection (liftedExponential t) = DiagonalTorus.gauge t.diag := rfl

theorem coverProjection_base (t : TorusAngles) :
    pairProjection (base t) = (DiagonalTorus.gauge t.diag, 1) :=
  Prod.ext (coverProjection_liftedExponential t) (map_one coverProjection)

theorem base_core {p : Slope} {t : TorusAngles}
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z) :
    CoreHolonomy p (pairProjection (base t)) := by
  rw [coverProjection_base]
  exact ⟨ht, rfl⟩

theorem centralInvolution_ne_one : centralInvolution ≠ 1 := by
  intro h
  apply GaugeGroup.minus
  simpa [centralInvolution] using congrArg (UniversalGaugeCover.pr 1) h

theorem centralInvolution_mul_centralInvolution : centralInvolution * centralInvolution = 1 := by
  apply UniversalGaugeCover.ext
  · intro i; by_cases hi : i = 0 <;> simp [centralInvolution, hi]
  · simp [centralInvolution]

theorem centralInvolution_coverProjection : coverProjection centralInvolution = 1 := by
  change GaugeGroup.proj0 (UniversalGaugeCover.toLift0 _) = _
  convert GaugeGroup.proj0_k2 using 2
  apply CoveringGaugeGroup.ext
  · intro i; simp [centralInvolution, GaugeGroup.k2]
  · simp [centralInvolution, GaugeGroup.k2]

theorem kernel_cases {x : UniversalGaugeCover} (hx : coverProjection x = 1) (hl : x.last = 0) :
    x = 1 ∨ x = centralInvolution := by
  have h₁ : (1 : Circle) ≠ -1 := by
    intro h
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this
  rcases (GaugeGroup.proj0_eq_one (UniversalGaugeCover.toLift0 x)).mp hx with h | h | h | h
  · left; apply UniversalGaugeCover.ext
    · intro i; simpa using congrArg (CoveringGaugeGroup.pr i) h
    · simpa using hl
  · exact (h₁ (by simpa [GaugeGroup.k1, hl] using congrArg CoveringGaugeGroup.last h)).elim
  · right; apply UniversalGaugeCover.ext
    · intro i; simpa [centralInvolution, GaugeGroup.k2] using congrArg (CoveringGaugeGroup.pr i) h
    · simpa [centralInvolution] using hl
  · exact (h₁ (by simpa [GaugeGroup.k1, GaugeGroup.k2, hl] using congrArg CoveringGaugeGroup.last h)).elim

/-- A permitted shift has trivial second component. Its first component has
zero last coordinate, so kernel analysis reduces to the B,C sign. -/
theorem permits_cases {t : TorusAngles} {w : LiftedPair} (hw : Permits t w) :
    w = 1 ∨ w = (centralInvolution, 1) := by
  obtain ⟨h₁, h₂⟩ := conj_prod.mp hw.2
  change IsConj (w.1 * liftedExponential t) (liftedExponential t) at h₁
  change IsConj (w.2 * 1) 1 at h₂
  rw [mul_one, isConj_one_left] at h₂
  have hl : w.1.last = 0 := by
    obtain ⟨g, hg⟩ := isConj_iff.mp h₁
    have := congrArg UniversalGaugeCover.last hg
    simp only [UniversalGaugeCover.last_mul, UniversalGaugeCover.last_inv] at this
    linarith
  rcases kernel_cases (congrArg Prod.fst hw.1) hl with h | h
  · exact Or.inl (Prod.ext h h₂)
  · exact Or.inr (Prod.ext h h₂)

theorem permits_finite (t : TorusAngles) :
    Set.Finite {w | Permits t w} :=
  ((Set.finite_singleton (centralInvolution, 1)).insert 1).subset fun _ h => permits_cases h

/-- In the new case the B,C sign is also excluded: take p-th powers, which are central. -/
theorem permits_new {k : ℕ} {t : TorusAngles}
    (ht : DiagonalTorus.gauge t.diag ^ (Slope.new k).multiplicity = GaugeGroup.z)
    {w : LiftedPair} (hw : Permits t w) :
    w = 1 := by
  rcases permits_cases hw with h | rfl
  · exact h
  exfalso
  have h : IsConj (centralInvolution * liftedExponential t) (liftedExponential t) := (conj_prod.mp hw.2).1
  let p := (Slope.new k).multiplicity
  change DiagonalTorus.gauge t.diag ^ p = _ at ht
  have htp : coverProjection (liftedExponential t ^ p) = GaugeGroup.z := by rw [map_pow, coverProjection_liftedExponential, ht]
  have he : (centralInvolution * liftedExponential t) ^ p = liftedExponential t ^ p :=
    conj_eq (h.pow p) (central (by rw [htp]; exact fun g => (GaugeGroup.commute_z g).symm))
  have hbc : Commute centralInvolution (liftedExponential t) := central (by rw [centralInvolution_coverProjection]; simp) _
  have hc : centralInvolution ^ p = centralInvolution := by
    have hp : p = 2 * (4 * k + 1) + 1 := by
      change 8 * k + 3 = _
      omega
    rw [hp, pow_succ, pow_mul, pow_two, centralInvolution_mul_centralInvolution, one_pow, one_mul]
  rw [hbc.mul_pow, hc] at he
  exact centralInvolution_ne_one (mul_right_cancel (he.trans (one_mul _).symm))

open Yamabe.TorusCap.Chambers
open scoped Real

theorem permits_active : Permits active₂ (centralInvolution, 1) := by
  have h : IsConj (centralInvolution * liftedExponential active₂) (liftedExponential active₂) := by
    apply isConj_univ
    · intro i
      have hzero : (UniversalGaugeCover.pr i (liftedExponential active₂) : ℍ).re = 0 := by
        simp only [liftedExponential, UniversalGaugeCover.pr_mk, TorusAngles.diag, Sp1.diag_cos]
        have he : active₂ i.castSucc = 1 / 4 := by fin_cases i <;> rfl
        rw [he, show 2 * π * (1 / 4) = π / 2 by ring, Real.cos_pi_div_two]
      rw [map_mul, Sp1.isConj_iff_re]
      by_cases hi : i = 0
      · rw [show UniversalGaugeCover.pr i centralInvolution = 1 by simp [centralInvolution, hi], one_mul]
      · rw [show UniversalGaugeCover.pr i centralInvolution = -1 by simp [centralInvolution, hi],
          neg_one_mul, Sp1.coe_neg, Quaternion.re_neg, hzero, neg_zero]
    · simp [centralInvolution]
  exact ⟨Prod.ext centralInvolution_coverProjection (map_one coverProjection),
    conj_prod.mpr ⟨h, by rw [Prod.snd_mul, one_mul]⟩⟩

theorem active_neg_conj :
    IsConj (base (-active₂)) (base active₂) := by
  refine conj_prod.mpr ⟨?_, IsConj.refl _⟩
  apply isConj_univ
  · intro i
    simp only [base, liftedExponential, UniversalGaugeCover.pr_mk, Sp1.isConj_iff_re, TorusAngles.diag,
      Sp1.diag_cos, Pi.neg_apply, mul_neg, Real.cos_neg]
  · simp [base, liftedExponential, active₂]

/-! ## Deck shifts of a marked class -/

theorem near_kernel_iff {r : ℝ} {x y w : LiftedPair} (hw : pairProjection w = 1) :
    Near r (w * x) (w * y) ↔ Near r x y := by
  refine ⟨fun h => ?_, fun h => h.near_mul_left (kernel_central hw)⟩
  have hwi : pairProjection w⁻¹ = 1 := by rw [map_inv, hw, inv_one]
  simpa only [inv_mul_cancel_left] using h.near_mul_left (kernel_central hwi)

/-- For a valid label, whether `x` in the lifted window is near a given
(deck-shifted) base class is locally constant (one neighborhood for all shifts).
If along an ultrafilter converging to `x` we have chosen at each point such
a nearby shift, this shift is eventually constant (only finitely many
ambiguities from permitted shifts). -/
theorem near_shift_limit {p : Slope} {t : TorusAngles}
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)
    {I : Type} (U : Ultrafilter I) (f w : I → LiftedPair) (x : LiftedPair)
    (hf : Tendsto f (U : Filter I) (𝓝 x))
    (hx : pairProjection x ∈ window p)
    (h : ∀ᶠ i in (U : Filter I),
      pairProjection (w i) = 1 ∧ Near (separationRadius p) (f i) (w i * base t)) :
    ∃ v, pairProjection v = 1 ∧ Near (separationRadius p) x (v * base t) ∧
      ∀ᶠ i in (U : Filter I), w i = v := by
  obtain ⟨y, hy, hxy⟩ := near_of_window hx
  -- Eventually the shifted classes must coincide at the class of y.
  have ev : ∀ᶠ i in (U : Filter I),
      pairProjection (w i) = 1 ∧ IsConj y (w i * base t) := by
    filter_upwards [h, hf.eventually hxy.eventually] with i hi hiy
    refine ⟨hi.1, near_unique hy ?_ hiy hi.2⟩
    rw [map_mul, hi.1, one_mul]
    exact base_core ht

  -- So the shift itself is determined up to at most the B,C sign.
  obtain ⟨j, hj, ej⟩ := ev.exists
  have hj' : pairProjection (w j)⁻¹ = 1 := by rw [map_inv, hj, inv_one]
  have ev₂ : ∀ᶠ i in (U : Filter I), w i = w j ∨ w i = w j * (centralInvolution, 1) := by
    filter_upwards [ev] with i hi
    have hp : Permits t ((w j)⁻¹ * w i) := by
      constructor
      · rw [map_mul, hj', hi.1, one_mul]
      · simpa only [mul_assoc, inv_mul_cancel_left] using
          isConj_mul_left (hi.2.symm.trans ej) (kernel_central hj')
    rcases permits_cases hp with e | e
    · left
      simpa only [mul_one] using inv_mul_eq_iff_eq_mul.mp e
    · right; exact inv_mul_eq_iff_eq_mul.mp e
  obtain ⟨v, hv⟩ : ∃ v, ∀ᶠ i in (U : Filter I), w i = v :=
    (Ultrafilter.eventually_or.mp ev₂).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  obtain ⟨i, rfl, hi, ei⟩ := (hv.and ev).exists
  exact ⟨_, hi, hxy.right ei, hv⟩

end Yamabe.TorusCap.Marking.Label

end

end

end OAI
