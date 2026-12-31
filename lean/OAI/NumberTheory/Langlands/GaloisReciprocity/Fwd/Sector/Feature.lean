module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.ForwardCore
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Feature space realization

On the finite-dimensional span of marker support, each empirical kernel
has a Euclidean factorization of bounded dimension. If diagonal empiricals
converge to one in measure, subsequential compactness on this span yields
a linear factorization of the limit; take its image to avoid redundant
dimensions. We take the new marker space to be the support after this
map (extended arbitrarily off the span); thus it is compact in the unit
sphere and spans.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open scoped ComplexConjugate
open Module

namespace Feature

abbrev Vec (d : ℕ) := EuclideanSpace ℂ (Fin d)


private theorem realize {W : Submodule ℂ Trial} [FiniteDimensional ℂ W] (n : ℕ) :
    ∃ d : Fin (finrank ℂ W + 1), ∃ f : W →ₗ[ℂ] Vec d,
      ∀ x y, inner ℂ (f x) (f y) = empirical n x y := by
  let g : W →ₗ[ℂ] Vec n :=
    { toFun x := WithLp.toLp 2 (fun i => x.val i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e := (stdOrthonormalBasis ℂ g.range).repr
  let c := (↑(√n) : ℂ)⁻¹
  refine ⟨⟨_, Nat.lt_succ_of_le g.finrank_range_le⟩,
    c • (e.toLinearEquiv.toLinearMap.comp g.rangeRestrict), fun x y => ?_⟩
  change inner ℂ (c • e _) (c • e _) = _
  have cn : conj c * c = (n : ℂ)⁻¹ := by
    rw [show conj c = c by simp [c], ← sq, show c = (↑(√n) : ℂ)⁻¹ from rfl, inv_pow,
      ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, cn, e.inner_map_map]
  change _ * inner ℂ (g x) (g y) = _
  rw [PiLp.inner_apply, empirical, div_eq_inv_mul, ← Fin.sum_univ_eq_sum_range]
  exact congrArg _ <| Finset.sum_congr rfl fun i _ => mul_comm (y.val i) _

variable {σ : Measure Trial}

abbrev hull (σ : Measure Trial) := Submodule.span ℂ σ.support


private theorem full [FiniteDimensional ℂ (hull σ)] (V : Submodule ℂ (hull σ))
    (h : ∀ᵐ x ∂σ, ∀ hx : x ∈ hull σ, (⟨x,hx⟩ : hull σ) ∈ V) :
    ∀ x, x ∈ V := by
  have cl := ((hull σ).closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isClosedMap _
    V.closed_of_finiteDimensional)
  have top : hull σ ≤ V.map (hull σ).subtype := by
    refine Submodule.span_le.mpr (Measure.support_subset_of_isClosed cl ?_)
    filter_upwards [Measure.support_mem_ae, h] with x hx h
    exact ⟨_, h (Submodule.subset_span hx), rfl⟩
  intro x
  obtain ⟨y,hy,e⟩ := top x.2
  exact (Subtype.ext e : y = x) ▸ hy

private theorem compact [FiniteDimensional ℂ (hull σ)] {d : ℕ}
    (f : ℕ → hull σ →ₗ[ℂ] Vec d)
    (h : ∀ᵐ x ∂σ, ∀ hx : x ∈ hull σ,
      Tendsto (fun n => inner ℂ (f n ⟨x,hx⟩) (f n ⟨x,hx⟩)) atTop (𝓝 1)) :
    ∃ (u : ℕ → ℕ) (g : hull σ →ₗ[ℂ] Vec d), Tendsto u atTop atTop ∧
      ∀ x, Tendsto (fun n => f (u n) x) atTop (𝓝 (g x)) := by
  let V : Submodule ℂ (hull σ) :=
    { carrier := {x | ∃ C : ℝ, ∀ n, ‖f n x‖ ≤ C}
      zero_mem' := ⟨0, fun n => by simp⟩
      add_mem' := by
        rintro x y ⟨c,hc⟩ ⟨d,hd⟩
        exact ⟨c+d, fun n => by
          rw [map_add]; exact (norm_add_le ..).trans (add_le_add (hc n) (hd n))⟩
      smul_mem' := by
        rintro a x ⟨c,hc⟩
        exact ⟨‖a‖ * c, fun n => by
          rw [map_smul, norm_smul]
          exact mul_le_mul_of_nonneg_left (hc n) (norm_nonneg _)⟩ }
  have bound : ∀ x, x ∈ V := by
    apply full
    filter_upwards [h] with x hx hw
    have t := (Complex.continuous_re.continuousAt.tendsto.comp (hx hw)).sqrt
    simp only [Function.comp_def, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)] at t
    obtain ⟨c,hc⟩ := t.bddAbove_range
    exact ⟨c, fun n => hc (mem_range_self n)⟩
  let b := finBasis ℂ (hull σ)
  choose c hc using show ∀ i, ∃ c, ∀ n, ‖f n (b i)‖ ≤ c from fun _ => bound _
  obtain ⟨v,_,u,hu,ht⟩ := (isCompact_pi_infinite (fun i => isCompact_closedBall 0 (c i))).tendsto_subseq
    (x := fun n i => f n (b i)) (fun n i => by simpa using hc i n)
  refine ⟨u, b.constr ℂ v, hu.tendsto_atTop, fun x => ?_⟩
  rw [Basis.constr_apply_fintype ℂ b v]
  refine (tendsto_finsetSum _ fun i _ => ((tendsto_pi_nhds.mp ht) i).const_smul _).congr ?_
  intro n
  change ∑ i, b.equivFun x i • f (u n) (b i) = _
  simp_rw [← map_smul]
  rw [← map_sum, b.sum_equivFun]

variable {r : ℕ → ℕ} [FiniteDimensional ℂ (hull σ)]

private theorem reduce
    (ha : TendstoInMeasure σ (fun n x => empirical (r n) x x) atTop (fun _ => (1 : ℂ))) :
    ∃ (d : ℕ) (g : hull σ →ₗ[ℂ] Vec d) (u : ℕ → ℕ), Tendsto u atTop atTop ∧
      Function.Surjective g ∧
      ∀ x y : hull σ, Tendsto (fun n => empirical (r (u n)) x y)
        atTop (𝓝 (inner ℂ (g x) (g y))) := by
  obtain ⟨a,hmono,he⟩ := ha.exists_seq_tendsto_ae
  obtain ⟨d,hd⟩ := frequently_exists.mp
    (Frequently.of_forall (f := atTop) fun n => realize (W := hull σ) (r (a n)))
  choose b hb hx using frequently_atTop.1 hd
  choose f hf using hx
  have bt : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
  obtain ⟨c,g,ct,gg⟩ := compact f (he.mono fun x h hw =>
    (h.comp bt).congr fun n => (hf n ⟨x,hw⟩ ⟨x,hw⟩).symm)
  let e := (stdOrthonormalBasis ℂ g.range).repr
  refine ⟨_, e.toLinearEquiv.toLinearMap.comp g.rangeRestrict, a ∘ b ∘ c,
    hmono.tendsto_atTop.comp (bt.comp ct), e.surjective.comp g.surjective_rangeRestrict,
    fun x y => ?_⟩
  change Tendsto _ _ (𝓝 (inner ℂ (e _) (e _)))
  rw [e.inner_map_map]
  exact ((gg x).inner (gg y)).congr fun _ => hf _ _ _


theorem realization [IsProbabilityMeasure σ]
    (ha : TendstoInMeasure σ (fun n x => empirical (r n) x x) atTop (fun _ => (1 : ℂ))) :
    ∃ (d : ℕ) (M : Set (Vec d)) (f : Trial → M) (u : ℕ → ℕ) (E : Set Trial),
      IsCompact M ∧ (∀ y ∈ M, ‖y‖ = 1) ∧ Submodule.span ℂ M = ⊤ ∧
      Measurable f ∧ (σ.map f).support = univ ∧
      Tendsto u atTop atTop ∧ MeasurableSet E ∧ E ∈ ae σ ∧
      ∀ x ∈ E, ∀ y ∈ E, Tendsto (fun n => empirical (r (u n)) x y)
        atTop (𝓝 (inner ℂ (f x).val (f y).val)) := by
  classical
  obtain ⟨d,g,u,hu,hs,ge⟩ := reduce ha
  let W : Set Trial := hull σ
  let p : Trial → Vec d := fun x => if h : x ∈ W then g ⟨x,h⟩ else 0
  have mw : MeasurableSet W := (hull σ).closed_of_finiteDimensional.measurableSet
  have aw : W ∈ ae σ := mem_of_superset Measure.support_mem_ae Submodule.subset_span
  have mp : Measurable p := Measurable.dite
    g.continuous_of_finiteDimensional.measurable measurable_const mw
  let M := (σ.map p).support
  have cl : IsClosed M := Measure.isClosed_support
  have gold : p ⁻¹' M ∈ ae σ := ae_of_ae_map mp.aemeasurable Measure.support_mem_ae
  have unit : M ⊆ Metric.sphere 0 1 := by
    apply Measure.support_subset_of_isClosed Metric.isClosed_sphere
    rw [mem_ae_map_iff mp.aemeasurable Metric.isClosed_sphere.measurableSet]
    obtain ⟨v,hv,e⟩ := (ha.comp hu).exists_seq_tendsto_ae
    filter_upwards [aw, e] with x hx he
    have eq := tendsto_nhds_unique ((ge ⟨x,hx⟩ ⟨x,hx⟩).comp hv.tendsto_atTop) he
    have sq : ‖g ⟨x,hx⟩‖ ^ 2 = 1 := by
      rw [inner_self_eq_norm_sq_to_K] at eq
      apply Complex.ofReal_injective
      rw [Complex.ofReal_one, Complex.ofReal_pow]
      exact eq
    rw [mem_preimage, Metric.mem_sphere, dist_zero_right, show p x = _ from dite_eq_left hx]
    nlinarith [norm_nonneg (g ⟨x,hx⟩)]
  obtain ⟨x,hx⟩ := Filter.nonempty_of_mem gold
  let y : M := ⟨p x, hx⟩
  let back : Vec d → M := fun z => if h : z ∈ M then ⟨z,h⟩ else y
  have mb : Measurable back := Measurable.dite measurable_id measurable_const cl.measurableSet
  let f := back ∘ p
  have mf := mb.comp mp
  have eq z (hz : p z ∈ M) : (f z).val = p z := by simp [f,back,hz]
  refine ⟨d,M,f,u,W ∩ (p ⁻¹' M), (isCompact_sphere ..).of_isClosed_subset cl unit,
    fun _ h => by simpa using unit h, ?_, mf, ?_, hu,
    mw.inter (mp cl.measurableSet), inter_mem aw gold, ?_⟩
  · have hm := full ((Submodule.span ℂ M).comap g) (Eventually.mono gold fun z hz hw => by
      change p z ∈ M at hz
      change z ∈ W at hw
      unfold p at hz; rw [dite_eq_left hw] at hz
      exact Submodule.subset_span hz)
    apply top_unique
    rintro v _
    obtain ⟨z,rfl⟩ := hs v
    exact hm z
  · have m := Measure.map_map (μ := σ) measurable_subtype_coe mf
    have e : (σ.map f).map Subtype.val = σ.map p :=
      m.trans (Measure.map_congr (Eventually.mono gold fun z => eq z))
    have closed := cl.isClosedEmbedding_subtypeVal.isClosedMap _
      (Measure.isClosed_support (μ := σ.map f))
    have sub : M ⊆ Subtype.val '' (σ.map f).support := by
      apply Measure.support_subset_of_isClosed closed
      rw [← e, mem_ae_map_iff measurable_subtype_coe.aemeasurable closed.measurableSet]
      exact Eventually.mono Measure.support_mem_ae fun z hz => ⟨z,hz,rfl⟩
    apply eq_univ_of_forall
    intro z
    obtain ⟨z',hz,eq⟩ := sub z.2
    exact (Subtype.ext eq : z' = z) ▸ hz
  · rintro v ⟨h1,h2⟩ w ⟨h3,h4⟩
    rw [eq _ h2, eq _ h4, show p v = _ from dite_eq_left h1, show p w = _ from dite_eq_left h3]
    exact ge ⟨v,h1⟩ ⟨w,h3⟩

end Feature
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
