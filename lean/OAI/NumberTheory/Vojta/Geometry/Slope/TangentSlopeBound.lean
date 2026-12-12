module

public import OAI.NumberTheory.Vojta.Geometry.Slope.TangentSlopeCriterion
public import OAI.NumberTheory.Vojta.Geometry.Foliation.Algebraicity
import OAI.NumberTheory.Vojta.Geometry.Slope.TangentMetric
import OAI.NumberTheory.Transcendence.Arith.Gauge.Pivot
import OAI.NumberTheory.Transcendence.Fields.Kaehler

noncomputable section

open MeasureTheory Module KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {V k K ι J U : Type} [MeasurableSpace V] [Field k] [Field K] [Algebra k K]
  [Fintype ι] [AddCommGroup U] [Module K U]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

/-- Approximate a bounded lattice from inside by a finite free one. -/
lemma exists_close_basis [DecidableEq ι] (L : Submodule (G.localO v) U)
    (b : Basis ι K U) {C : ℝ}
    (h : ∀ w : ι → U, (∀ i, w i ∈ L) → G.abs v (b.det w) ≤ C)
    (b₀ : Basis ι K U) (h₀ : ∀ i, b₀ i ∈ L)
    {c : ℝ} (hc : 1 < c) :
    ∃ a : Basis ι K U, (∀ i, a i ∈ L) ∧ ∀ x ∈ L, ∀ i, G.abs v (a.repr x i) ≤ c := by
  let S := (fun w => G.abs v (b.det w)) '' {w : ι → U | ∀ i, w i ∈ L}
  have hb : BddAbove S := ⟨C, Set.forall_mem_image.mpr h⟩
  have mem : G.abs v (b.det b₀) ∈ S := ⟨b₀, h₀, rfl⟩
  have pos : 0 < sSup S :=
    ((G.abs v).pos (b.isUnit_det b₀).ne_zero).trans_le (le_csSup hb mem)
  obtain ⟨_, ⟨w, hw, rfl⟩, hi⟩ :=
    exists_lt_of_lt_csSup ⟨_, mem⟩ (div_lt_self pos hc)
  have pc := zero_lt_one.trans hc
  have pa := (div_pos pos pc).trans hi
  obtain ⟨a, rfl⟩ := Gauge.exists_basis_det b ((map_ne_zero _).mp pa.ne')
  refine ⟨a, hw, fun x hx i => ?_⟩
  exact le_of_mul_le_mul_left ((cramer_bound L b (fun _ h => le_csSup hb ⟨_, h, rfl⟩)
    a hw hx i).trans ((div_lt_iff₀ pc).mp hi).le) pa

lemma DetBound.ae_close_basis [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) :
    ∀ᵐ v ∂G.μ, ∀ c : ℝ, 1 < c →
      ∃ (J : Type) (_ : Fintype J) (a : Basis J K Ω[K⁄k]),
        (∀ j, a j ∈ G.lat k τ v) ∧
        ∀ ω ∈ G.lat k τ v, ∀ j, G.abs v (a.repr ω j) ≤ c := by
  classical
  obtain ⟨J, hJ, _, ht, b, hb⟩ := differential_basis k K
  obtain ⟨_, -, -, hd⟩ := h ht b LinearMap.id Function.injective_id hb
  obtain ⟨_, -, hs⟩ := G.scale_basis τ b hb
  filter_upwards [hd] with v hv c hc
  choose x hx _ hm using hs v
  have hu (j : J) : IsUnit (x j) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero _).mp ((Real.exp_pos _).trans_le (hx j)).ne')
  exact ⟨J, hJ, exists_close_basis _ b hv (b.isUnitSMul hu)
    (fun j => by rw [Basis.isUnitSMul_apply]; exact hm j) hc⟩

lemma dualBasis_det [DecidableEq ι] (b e : Basis ι K U) :
    e.dualBasis.det b.dualBasis = b.det e := by
  have h : e.dualBasis.toMatrix b.dualBasis = (b.toMatrix e).transpose := by
    ext i j
    rw [Basis.toMatrix_apply, Basis.dualBasis_repr, Basis.dualBasis_apply]
    rfl
  rw [Basis.det_apply, Basis.det_apply, h, Matrix.det_transpose]

/-- Tangent projection induced by an inclusion `f`. -/
def project (f : U →ₗ[K] Ω[K⁄k]) : Derivation k K K →ₗ[K] Dual K U :=
  f.dualMap.comp pair.toLinearMap

lemma project_onto {f : U →ₗ[K] Ω[K⁄k]} (hf : Function.Injective f) :
    Function.Surjective (project f) :=
  (LinearMap.dualMap_surjective_of_injective hf).comp pair.surjective

lemma quotient_det_estimate [DecidableEq ι] [Fintype J]
    (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    {p : UltrametricSeminorm (G.abs v) (Derivation k K K)} (hp : G.IsPolar τ v p)
    (b : Basis ι K U) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w : ι → U, (∀ i, f (w i) ∈ G.lat k τ v) → G.abs v (b.det w) ≤ C)
    (a : Basis J K Ω[K⁄k]) (ha : ∀ j, a j ∈ G.lat k τ v)
    {c : ℝ} (hc : ∀ ω ∈ G.lat k τ v, ∀ j, G.abs v (a.repr ω j) ≤ c) :
    (p.quotient (G.nonarch v) (project f) (project_onto hf)).det b.dualBasis ≤
      C * c ^ Fintype.card ι := by
  let q := p.quotient (G.nonarch v) (project f) (project_onto hf)
  let test := a.equivFun.toLinearMap.comp f
  have hi : Function.Injective test := a.equivFun.injective.comp hf
  -- Select a pivot basis e of U: integral combinations of the a,
  -- dual basis lifted from the a-coordinates.
  obtain ⟨e, piv, small⟩ := Gauge.exists_pivot_small (G.abs v) b hi
  have mem i : f (e i) ∈ G.lat k τ v := by
    rw [← a.sum_repr (f (e i))]
    exact Submodule.sum_mem _ fun j _ => lat_smul_mem (small i j) (ha j)
  have norm i : q (e.dualBasis i) ≤ c := by
    obtain ⟨j, hj⟩ := piv i
    obtain ⟨d, hd⟩ := (pair (k := k)).surjective (a.coord j)
    have eq : project f d = e.dualBasis i := by
      ext x
      change pair d (f x) = _
      rw [hd, Basis.dualBasis_apply]
      exact hj x
    rw [← eq]
    refine (p.quotient_le _ _ _ d).trans ((hp d _).mpr fun ω hω => ?_)
    rw [hd]
    exact hc ω hω j
  refine (q.det_le b.dualBasis e.dualBasis).trans ?_
  rw [dualBasis_det, ← Finset.card_univ, ← Finset.prod_const]
  exact mul_le_mul (h e mem)
    (Finset.prod_le_prod₀ (fun _ _ => q.nonneg _) (fun i _ => norm i))
    (Finset.prod_nonneg (fun _ _ => q.nonneg _)) hC

variable [CharZero K] [FiniteDimensional K (Derivation k K K)]
  {m : AdelicMetric G (Derivation k K K)}

open Filter Topology in
lemma DetBound.deg_project [FiniteDimensional K U]
    (h : G.DetBound k τ) (hm : m.Good)
    (hp : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v))
    {t : ι → K} (ht : AlgebraicIndependent k t)
    (b : Basis ι K U) (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    (hb : ∀ i, f (b i) = D k K (t i)) :
    (m.sub (LinearMap.ker (project f))).deg ≤ m.deg := by
  classical
  obtain ⟨g, hg, hi, hd⟩ := h ht b f hf hb
  have hq := hm.quotient (project f) (project_onto hf)
  rw [hm.deg_ker_quotient (project f) (project_onto hf), le_add_iff_nonneg_right,
    hq.deg_eq b.dualBasis, neg_nonneg]
  refine (integral_mono_ae (hq.integrable_det _) hg ?_).trans hi
  filter_upwards [hd, hp, h.ae_close_basis, hq.ae_det_pos b.dualBasis]
    with v hv hp approx pos
  rw [Real.log_le_iff_le_exp pos]
  -- c → 1 from above
  have t1 : Tendsto id (𝓝[>] (1 : ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lim := (t1.pow (Fintype.card ι)).const_mul (Real.exp (g v))
  rw [one_pow, mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with c hc
  obtain ⟨_, _, a, ha, hca⟩ := approx c hc
  exact quotient_det_estimate f hf hp b (Real.exp_nonneg _) hv a ha hca

lemma DetBound.deg_ker (h : G.DetBound k τ) (hm : m.Good)
    (hp : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v))
    {t : ι → K} (ht : AlgebraicIndependent k t)
    (S : Submodule K (Derivation k K K))
    (hS : ∀ d : Derivation k K K, d ∈ S ↔ ∀ i, d (t i) = 0) :
    (m.sub S).deg ≤ m.deg := by
  let W := Submodule.span K (Set.range (D k K ∘ t))
  let b : Basis ι K W :=
    Basis.span (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp ht)
  have hb (i) : W.subtype (b i) = D k K (t i) := by rw [Basis.span_apply]; rfl
  have := finite_differentials k K
  have val d i : project W.subtype d (b i) = d (t i) := by
    change pair d (W.subtype (b i)) = _
    rw [hb, pair_D]
  have eq : S = LinearMap.ker (project W.subtype) := by
    ext d
    rw [hS, LinearMap.mem_ker]
    constructor
    · exact fun hd => b.ext (fun i => (val d i).trans (hd i))
    · intro hd i
      rw [← val, hd]
      rfl
  rw [eq]
  exact h.deg_project hm hp ht b W.subtype W.injective_subtype hb

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

namespace OAI.NumberTheory.Vojta.Geometry

public theorem tangentBound_of_transfer
    (iso : DlogIsometry) (transfer : Foliation.Transfer) : TangentBound := by
  intro K V k _ _ _ _ _ _ _ G τ hk hs hj
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hd : G.DetBound k τ := hj.detBound hs hk iso
  obtain ⟨m, polar⟩ := hd.exists_polar
  have good := hd.good_polar hs.meas polar
  refine ⟨m, good, transfer k K V G m good ?_
    (fun _ _ _ ht => hd.deg_ker good polar ht), ?_⟩
  · filter_upwards [polar, good.ae_nd] with v hp hnd
    exact ⟨hp.strict hnd, hp.preserve, hp.bracket⟩
  · filter_upwards [polar, good.ae_nd] with v hp hnd
    exact ⟨hp.strict hnd, hp.test⟩

end OAI.NumberTheory.Vojta.Geometry
