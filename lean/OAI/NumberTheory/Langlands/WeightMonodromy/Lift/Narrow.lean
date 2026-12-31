module

public import OAI.ArithmeticGeometry.Langlands.ExpEstimates
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.FrameAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Twist
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Core
import OAI.ArithmeticGeometry.Langlands.PadicBanachLog

/-!
# Narrow twists cluster at the Galois group

We prove by an ultrafilter argument that an open neighborhood of the
Galois group in the space of twists contains all twists of sufficiently
small width. Composing a twist with θ gives a second θ-map; it respects
the kernel of the original one up to small errors, so is tightly constrained
on lifts of algebraic numbers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands

open FF Polynomial Filter Topology

variable {p : ℕ} [Fact p.Prime]

namespace Twist

open RingTheory.Langlands

variable [Theory] {I J : Region}

def mapB (g : Twist p) (I : Region) : Bt p (Cp p) I →ₐ[ℚ_[p]] Bt p (Cp p) I :=
  B.map p I g.hom (fun x => (g.norm_hom x).le)

@[simp] lemma mapB_one (x : Bt p (Cp p) I) : mapB 1 I x = x :=
  B.map_eq_id one_hom x

lemma mapB_mul (g h : Twist p) (x : Bt p (Cp p) I) :
    mapB (g*h) I x = mapB g I (mapB h I x) :=
  (B.map_map x).symm

lemma mapB_gal (g : Gp p) (x : Bt p (Cp p) I) : mapB (gal g) I x = g • x := rfl

lemma mapB_res (g : Twist p) (h : J ≤ I) (x : Bt p (Cp p) I) :
    g.mapB J (B.res p _ h x) = B.res p _ h (g.mapB I x) :=
  B.map_res x

@[fun_prop] lemma continuous_act (x : Bt p (Cp p) I) :
    Continuous (fun g => mapB g I x) :=
  (B.continuous_map_family hom _ continuous_hom).comp (continuous_id.prodMk continuous_const)

variable [Theta]

def obs (g : Twist p) : Circle p →ₐ[ℚ_[p]] Cp p :=
  (theta p _).comp (g.mapB .unit)

@[simp] lemma obs_teich (g : Twist p) (x : Tilt p (Cp p)) :
    g.obs (B.teich p .unit x) = (g.hom x).sharp := by
  rw [obs, AlgHom.comp_apply, mapB, B.map_teich x False.elim, theta_teich]

lemma norm_obs_le (g : Twist p) (x) : ‖g.obs x‖ ≤ ‖x‖ := by
  refine (norm_theta_le _).trans ?_
  rw [B.norm_unit, B.norm_unit]
  exact B.gauss_map_le (Region.mem_unit.mpr rfl) x

@[fun_prop] lemma continuous_obs (g : Twist p) : Continuous g.obs :=
  continuous_theta.comp B.continuous_map

variable [TLaws]

local notation "t₀" => t p (Cp p) Region.unit

lemma obs_t (g : Twist p) : g.obs t₀ = pLog (g.hom (Tilt.eps p)).sharp := by
  rw [t, map_pLog_of_summable _ (g.continuous_obs)
    (isUnit_natCast_of_algebra ℚ_[p]) (summable_t _), obs_teich]
  rfl

lemma norm_obs_t (g : Twist p) (hg : g.width < pExpRadius p) : ‖g.obs t₀‖ = g.width := by
  rw [obs_t, norm_pLog p hg]
  rfl

omit [TLaws] in
lemma theta_strict (x : Cp p) : ∃ X, theta p (Cp p) X = x ∧ ‖X‖ = ‖x‖ := by
  obtain ⟨y, rfl⟩ := exists_tilt_val x
  refine ⟨_, theta_teich y, ?_⟩
  rw [B.norm_unit, B.gauss_teich (Region.mem_unit.mpr rfl) y False.elim, Real.rpow_one,
    Tilt.norm_sharp]

end Twist

private lemma ultra_mul {K : Type} [NormedField K] {α : Type} {l : Ultrafilter α} {f g : α → K}
    (h : Tendsto (fun a => f a * g a) l (𝓝 0)) : Tendsto f l (𝓝 0) ∨ Tendsto g l (𝓝 0) := by
  simp only [Metric.tendsto_nhds, dist_zero_right, norm_mul] at h ⊢
  by_contra hn
  rw [not_or] at hn
  obtain ⟨hf, hg⟩ := hn
  simp only [not_forall, not_eventually, Ultrafilter.frequently_iff_eventually, not_lt] at hf hg
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨s, hs, hg⟩ := hg
  obtain ⟨a, ha, h₁, h₂⟩ := ((h _ (mul_pos hr hs)).and (hf.and hg)).exists
  exact ha.not_ge (mul_le_mul h₁ h₂ hs.le (norm_nonneg _))

private lemma ultra_poly {K C : Type} [Field K] [NormedField C] [Algebra K C]
    {α : Type} {l : Ultrafilter α} {f : α → C}
    {q : K[X]} (hm : q.Monic) (hs : q.Splits)
    (h : Tendsto (fun a => aeval (f a) q) l (𝓝 0)) :
    ∃ x : K, Tendsto f l (𝓝 (algebraMap _ C x)) := by
  rw [hs.eq_prod_roots_of_monic hm] at h
  generalize q.roots = m at h
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one] at h
    exact (one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)).elim
  | @cons x m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C] at h
    rcases ultra_mul h with h|h
    · exact ⟨x, tendsto_sub_nhds_zero_iff.mp h⟩
    · exact ih h

namespace Twist

variable [Theory] [Theta] [TLaws] {l : Ultrafilter (Twist p)}
  (hn : Tendsto (width (p := p)) l (𝓝 0))

local notation "θ" => theta p (Cp p)

include hn

private lemma limit_zero {x : Circle p} (hx : θ x = 0) :
    Tendsto (fun g => obs g x) l (𝓝 0) := by
  obtain ⟨y, hy⟩ := (theta_eq_zero_iff x).mp hx
  rw [hy]
  have h := hn.mul_const ‖y‖
  rw [zero_mul] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hn.eventually (gt_mem_nhds (pExpRadius_pos p))] with g hg
  rw [map_mul, norm_mul, norm_obs_t _ hg]
  exact mul_le_mul_of_nonneg_left (norm_obs_le ..) (width_nonneg _)

private lemma limit_algebraic (x : QpBar p) :
    ∃ y : QpBar p, ∀ z, θ z = algebraMap _ _ x →
      Tendsto (fun g => obs g z) l (𝓝 (algebraMap _ _ y)) := by
  obtain ⟨z, hz⟩ := theta_surjective (p := p) (algebraMap _ (Cp p) x)
  let q := minpoly ℚ_[p] x
  have h : θ (aeval z q) = 0 := by
    rw [← aeval_algHom_apply, hz, aeval_algebraMap_apply, show aeval x q = 0 from minpoly.aeval ..,
      map_zero]
  have hm : q.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hy : ∃ y : QpBar p, Tendsto (fun g => obs g z) l (𝓝 (algebraMap _ _ y)) := by
    apply ultra_poly (hm.map (algebraMap _ _)) (IsAlgClosed.splits _)
    simp_rw [aeval_map_algebraMap, aeval_algHom_apply]
    exact limit_zero hn h
  obtain ⟨y, hy⟩ := hy
  refine ⟨y, fun z' hz' => ?_⟩
  have hk : θ (z' - z) = 0 := by rw [map_sub, hz, hz', sub_self]
  simpa only [map_sub, sub_add_cancel, zero_add] using (limit_zero hn hk).add hy

local notation "iC" => algebraMap (QpBar p) (Cp p)

private lemma limit_galois :
    ∃ σ : Gp p, ∀ x z, θ z = iC x → Tendsto (fun g => obs g z) l (𝓝 (σ • iC x)) := by
  choose f hf using limit_algebraic hn
  choose b hb using fun x => theta_surjective (p := p) (iC x)
  have h (x) := hf x _ (hb x)
  have co (a : ℚ_[p]) : f (algebraMap _ _ a) = algebraMap _ _ a := by
    apply (iC).injective
    rw [← IsScalarTower.algebraMap_apply]
    apply tendsto_nhds_unique (hf _ (algebraMap _ _ a) (by
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]))
    simp only [AlgHom.commutes]
    exact tendsto_const_nhds
  let e : QpBar p →ₐ[ℚ_[p]] QpBar p := {
    toFun := f
    commutes' := co
    map_zero' := by simpa using co 0
    map_one' := by simpa using co 1
    map_add' x y := (iC).injective (tendsto_nhds_unique
      (hf _ (b x + b y) (by simp only [map_add, hb]))
      (by simp only [map_add]; exact (h x).add (h y)))
    map_mul' x y := (iC).injective (tendsto_nhds_unique
      (hf _ (b x * b y) (by simp only [map_mul, hb]))
      (by simp only [map_mul]; exact (h x).mul (h y)))
  }
  refine ⟨AlgEquiv.ofBijective e (Algebra.IsAlgebraic.algHom_bijective e), fun x z hz => ?_⟩
  rw [Cp.smul_algebraMap]
  exact hf x z hz

private lemma limit_on_circle :
    ∃ σ : Gp p, ∀ z, Tendsto (fun g => obs g z) l (𝓝 (σ • θ z)) := by
  obtain ⟨σ, h⟩ := limit_galois hn
  refine ⟨σ, fun z => Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (Cp.denseRange p (θ z)) ε he
  obtain ⟨y, hy, hy'⟩ := theta_strict (θ z - iC x)
  have hz : θ (z-y) = iC x := by rw [map_sub, hy, sub_sub_cancel]
  filter_upwards [Metric.tendsto_nhds.mp (h x _ hz) ε he] with g hg
  refine (dist_triangle_max _ (σ • iC x) _).trans_lt (max_lt
    ((dist_triangle_max _ (g.obs (z-y)) _).trans_lt (max_lt ?_ hg)) ?_)
  · rw [dist_eq_norm, map_sub, sub_sub_cancel]
    exact (norm_obs_le ..).trans_lt (hy'.trans_lt ((dist_eq_norm ..).symm.trans_lt hx))
  · rw [(isometry_smul _ σ).dist_eq, dist_comm]
    exact hx

lemma limit_at_galois : ∃ σ : Gp p, l.toFilter ≤ 𝓝 (gal σ) := by
  obtain ⟨σ, h⟩ := limit_on_circle hn
  refine ⟨σ, tendsto_id'.mp (tendsto_of_sharp fun x => ?_)⟩
  rw [gal_hom, Tilt.sharp_smul]
  simpa only [id_eq, obs_teich, theta_teich] using h (B.teich p .unit x)

omit hn

lemma narrow {P : Twist p → Prop} (h : ∀ σ, ∀ᶠ g in 𝓝 (gal σ), P g) :
    ∃ r > (0 : ℝ), ∀ g : Twist p, g.width ≤ r → P g := by
  have hs : {g | P g} ∈ comap width (𝓝 0) := by
    refine mem_iff_ultrafilter.mpr fun u hu => ?_
    obtain ⟨σ, hσ⟩ := limit_at_galois (map_le_iff_le_comap.mpr hu)
    exact hσ (h σ)
  obtain ⟨r, hr, hs⟩ := (Metric.nhds_basis_closedBall.comap width).mem_iff.mp hs
  refine ⟨r, hr, fun g hg => hs ?_⟩
  simpa [abs_of_nonneg (width_nonneg _)]

end Twist
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
