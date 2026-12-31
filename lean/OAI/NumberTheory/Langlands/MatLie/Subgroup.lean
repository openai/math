module

public import OAI.NumberTheory.Langlands.MatLie.Banach
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Closed subgroup theorem for linear groups

Given a group embedded into a finite-dimensional real Banach algebra, consider
the tangent space, those vectors whose entire exponential curve belongs to the
group. By a secant argument this is a Lie subalgebra; slicing by a complementary
space shows that its exponential fills a neighborhood of the identity.
-/

open Filter Topology NormedSpace

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.MatLie

/-- Embedding a group into an algebra. -/
structure LinEmb (G A : Type*) [Group G] [TopologicalSpace G] [NormedRing A] where
  r : G →* A
  embedding : IsEmbedding r

attribute [local instance 80] ratAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G]

namespace LinEmb

variable (E : LinEmb G A)

@[expose] def Flow (x : A) : Prop :=
  ∀ t : ℝ, exp (t • x) ∈ Set.range E.r

lemma flow_smul {x : A} (hx : E.Flow x) (s : ℝ) : E.Flow (s • x) := by
  intro t
  rw [smul_smul]
  exact hx _

lemma exp_mem {x : A} (hx : E.Flow x) : exp x ∈ Set.range E.r := by simpa using hx 1

variable [FiniteDimensional ℝ A]

private lemma exp_neg_eq {x : A} {g : G} (h : E.r g = exp x) :
    E.r g⁻¹ = exp (-x) :=
  left_inv_eq_right_inv
    (show E.r g⁻¹ * E.r g = 1 by rw [← map_mul, inv_mul_cancel, map_one])
    (by rw [h, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero])

private lemma nsmul_mem {x : A} (hx : exp x ∈ Set.range E.r) (n : ℕ) :
    exp (n • x) ∈ Set.range E.r := by
  obtain ⟨g, hg⟩ := hx
  exact ⟨g ^ n, by rw [map_pow, hg, exp_nsmul]⟩

private lemma zsmul_mem {x : A} (hx : exp x ∈ Set.range E.r) (n : ℤ) :
    exp (n • x) ∈ Set.range E.r := by
  cases n with
  | ofNat k => simpa using E.nsmul_mem hx k
  | negSucc k =>
    rw [Int.negSucc_eq, neg_smul, ← Nat.cast_succ, natCast_zsmul]
    obtain ⟨g, hg⟩ := E.nsmul_mem hx (k + 1)
    exact ⟨_, E.exp_neg_eq hg⟩

private lemma flow_of_eventually {x : A}
    (h : ∀ᶠ t : ℝ in 𝓝 0, exp (t • x) ∈ Set.range E.r) : E.Flow x := by
  intro t
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat t).eventually h)).exists
  simpa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    using E.nsmul_mem he n

omit [FiniteDimensional ℝ A] in
private lemma tendsto_floor_smul {ι : Type*} {l : Filter ι} {u : ι → A}
    {c : ι → ℝ} {x : A} (hu : Tendsto u l (𝓝 0)) (h : Tendsto (fun i ↦ c i • u i) l (𝓝 x)) :
    Tendsto (fun i ↦ ⌊c i⌋ • u i) l (𝓝 x) := by
  have hz : Tendsto (fun i ↦ (c i - ⌊c i⌋) • u i) l (𝓝 0) := by
    refine squeeze_zero_norm (a := fun i ↦ ‖u i‖) (fun i ↦ ?_) (by simpa using hu.norm)
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [Int.lt_floor_add_one (c i)])
  simpa only [sub_smul, sub_sub_cancel, sub_zero, Int.cast_smul_eq_zsmul] using h.sub hz

variable [LocallyCompactSpace G]

private lemma secant {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → A}
    {c : ι → ℝ} {x : A} (hu : Tendsto u l (𝓝 0))
    (he : ∀ᶠ i in l, exp (u i) ∈ Set.range E.r)
    (h : Tendsto (fun i ↦ c i • u i) l (𝓝 x)) : E.Flow x := by
  obtain ⟨K, hK, hk⟩ := exists_compact_mem_nhds (1 : G)
  rw [E.embedding.isInducing.nhds_eq_comap, map_one] at hk
  obtain ⟨U, hU, hk⟩ := hk
  obtain ⟨V, hV, ho, h1⟩ := mem_nhds_iff.mp hU
  have hev : ∀ᶠ t : ℝ in 𝓝 0, exp (t • x) ∈ V :=
    (hasDerivAt_curve x).continuousAt.eventually (ho.mem_nhds (by simpa using h1))
  apply E.flow_of_eventually
  filter_upwards [hev] with t ht
  have hl : Tendsto (fun i ↦ exp (⌊t * c i⌋ • u i)) l (𝓝 (exp (t • x))) := by
    apply exp_continuous.continuousAt.tendsto.comp
    apply tendsto_floor_smul hu
    simpa [smul_smul] using h.const_smul t
  apply Set.image_subset_range E.r K
  apply (hK.image E.embedding.continuous).isClosed.mem_of_tendsto hl
  filter_upwards [he, hl.eventually (ho.mem_nhds ht)] with i hi hi'
  obtain ⟨g, hg⟩ := E.zsmul_mem hi ⌊t * c i⌋
  exact ⟨g, hk (show E.r g ∈ U from hV (hg.symm ▸ hi')), hg⟩

lemma flow_add {x y : A} (hx : E.Flow x) (hy : E.Flow y) : E.Flow (x + y) := by
  let F (t : ℝ) := exp (t • x) * exp (t • y)
  have h0 : F 0 = 1 := by simp [F]
  have hD : HasDerivAt F (x + y) 0 := by
    simpa using! (hasDerivAt_curve x).mul (hasDerivAt_curve y)
  have hl : Tendsto F (𝓝[≠] 0) (𝓝 1) :=
    h0 ▸ hD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hd : HasDerivAt (mlog ∘ F) (x + y) 0 :=
    (show HasFDerivAt mlog (1 : A →L[ℝ] A) (F 0) from h0.symm ▸ hasFDerivAt_mlog)
      |>.comp_hasDerivAt _ hD
  apply E.secant (c := fun t ↦ t⁻¹) (tendsto_mlog.comp hl)
  · filter_upwards [hl.eventually eventually_exp_mlog] with t ht
    rw [Function.comp_apply, ht]
    obtain ⟨a, ha⟩ := hx t
    obtain ⟨b, hb⟩ := hy t
    exact ⟨a * b, by rw [map_mul, ha, hb]⟩
  · simpa [h0] using hd.tendsto_slope_zero

@[expose] def tangent : Submodule ℝ A where
  carrier := {x | E.Flow x}
  add_mem' := E.flow_add
  smul_mem' t _ h := E.flow_smul h t
  zero_mem' t := ⟨1, by simp⟩

omit [LocallyCompactSpace G] [TopologicalSpace G] in
lemma _root_.OAI.NumberTheory.Langlands.MatLie.exp_smul_conj (r : G →* A) (g : G) (x : A) (t : ℝ) :
    exp (t • (r g * x * r g⁻¹)) = r g * exp (t • x) * r g⁻¹ := by
  rw [← smul_mul_assoc, ← mul_smul_comm]
  exact exp_units_conj (MonoidHom.toHomUnits r g) _

omit [LocallyCompactSpace G] in
lemma flow_conj {x : A} (hx : E.Flow x) (g : G) :
    E.Flow (E.r g * x * E.r g⁻¹) := by
  intro t
  rw [exp_smul_conj]
  obtain ⟨a, ha⟩ := hx t
  exact ⟨g * a * g⁻¹, by rw [map_mul, map_mul, ha]⟩

lemma flow_bracket {x y : A} (hx : E.Flow x) (hy : E.Flow y) :
    E.Flow (x * y - y * x) := by
  have h (t : ℝ) : exp (t • x) * y * exp (t • -x) ∈ E.tangent := by
    obtain ⟨g, hg⟩ := hx t
    rw [smul_neg, ← E.exp_neg_eq hg, ← hg]
    exact E.flow_conj hy g
  exact E.tangent.closed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_conj x y).tendsto_slope_zero
    (Eventually.of_forall fun t ↦ E.tangent.smul_mem _ (E.tangent.sub_mem (h _) (h _)))

private lemma slice (P : A →L[ℝ] A) (hP : ∀ x, E.Flow x → P x = x) :
    ∀ᶠ y in 𝓝 0, exp y ∈ Set.range E.r → P y = 0 → y = 0 := by
  by_contra! hn
  obtain ⟨u, hu, h⟩ := exists_seq_forall_of_frequently hn
  let v n := ‖u n‖⁻¹ • u n
  have hv (n : ℕ) : v n ∈ Metric.sphere 0 1 := by
    simpa [v, norm_smul] using inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h n).2.2)
  obtain ⟨x, hx, φ, hφ, hl⟩ := (isCompact_sphere ..).tendsto_subseq hv
  have he : E.Flow x :=
    E.secant (c := fun n ↦ ‖u (φ n)‖⁻¹)
      (hu.comp hφ.tendsto_atTop) (Eventually.of_forall fun _ ↦ (h _).1) hl
  have hz : P x = 0 :=
    (isClosed_eq P.continuous continuous_const).mem_of_tendsto hl
      (Eventually.of_forall fun n ↦ show P (v (φ n)) = 0 by simp [v, (h _).2.1])
  rw [hP x he] at hz
  simp [hz] at hx

lemma flow_mlog : ∀ᶠ x in 𝓝 1, x ∈ Set.range E.r → E.Flow (mlog x) := by
  obtain ⟨p, hp⟩ := E.tangent.subtype.exists_leftInverse_of_injective (by simp)
  let P : A →L[ℝ] A := (E.tangent.subtype.comp p).toContinuousLinearMap
  have hP x : E.Flow (P x) := (p x).2
  have hP' x (hx : E.Flow x) : P x = x :=
    congrArg Subtype.val (LinearMap.congr_fun hp ⟨x, hx⟩)
  let Q := 1 - P
  have hd := hasStrictFDerivAt_prod_exp P Q
  have he : P + Q = (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) := by ext; simp [Q]
  rw [he] at hd
  have hm := hd.map_nhds_eq_of_equiv
  simp only [map_zero, exp_zero, mul_one] at hm
  rw [← hm, eventually_map]
  have hp₀ : Tendsto P (𝓝 0) (𝓝 0) := by simpa using P.continuous.tendsto 0
  have hq₀ : Tendsto Q (𝓝 0) (𝓝 0) := by simpa using Q.continuous.tendsto 0
  filter_upwards [hq₀.eventually (E.slice P hP'), hp₀.eventually eventually_mlog_exp]
    with x hx hl
  rintro ⟨g, hg⟩
  obtain ⟨k, hk⟩ := E.exp_mem (hP x)
  have hz : Q x = 0 := by
    apply hx
    · exact ⟨k⁻¹ * g, by
        rw [map_mul, hg, ← hk, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
    · change P (x - P x) = 0
      rw [map_sub, hP' _ (hP x), sub_self]
  rw [hz, exp_zero, mul_one, hl]
  exact hP _

end LinEmb
end OAI.NumberTheory.Langlands.MatLie
