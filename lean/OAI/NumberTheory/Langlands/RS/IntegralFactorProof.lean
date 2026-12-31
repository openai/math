module

public import OAI.NumberTheory.Langlands.RS.IntegralFactorization.IntegralFactorAPI
public import OAI.NumberTheory.Langlands.RS.Projection
import OAI.NumberTheory.Langlands.RS.QRestrict
import OAI.NumberTheory.Langlands.HaarPi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.Langlands.RS.FactoredOps
import OAI.NumberTheory.Langlands.RSInvariance

/-! Integral factorization from Haar projection. -/

public section

open MeasureTheory Filter Topology TopologicalSpace

namespace OAI.NumberTheory.Langlands.RS

open MeasureTheory.Langlands

section Truncation

variable {G H : Type*} [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space G] [T2Space H] [SecondCountableTopology G] [SecondCountableTopology H]
  [Unimodular H]
  [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
  {ι : Type*} [Fintype ι] {G' H' : ι → Type*}
  [∀ i, Group (G' i)] [∀ i, Group (H' i)]
  [∀ i, TopologicalSpace (G' i)] [∀ i, TopologicalSpace (H' i)]
  [∀ i, IsTopologicalGroup (G' i)] [∀ i, IsTopologicalGroup (H' i)]
  [∀ i, LocallyCompactSpace (G' i)] [∀ i, LocallyCompactSpace (H' i)]
  [∀ i, T2Space (G' i)] [∀ i, T2Space (H' i)]
  [∀ i, SecondCountableTopology (G' i)] [∀ i, SecondCountableTopology (H' i)]
  [∀ i, Unimodular (H' i)]
  [∀ i, MeasurableSpace (G' i)] [∀ i, MeasurableSpace (H' i)]
  [∀ i, BorelSpace (G' i)] [∀ i, BorelSpace (H' i)]

private theorem integral_restrict_pi
    {j : H →* G} {j' : ∀ i, H' i →* G' i}
    (hj : IsClosedEmbedding j) (hj' : ∀ i, IsClosedEmbedding (j' i))
    {p : G →* ∀ i, G' i} {q : H →* ∀ i, H' i}
    (hp : Measurable p) (hq : Measurable q)
    (compat : ∀ h, p (j h) = MonoidHom.piMap j' (q h))
    {A : Subgroup G} (hA : IsOpen (A : Set G))
    {dh : Measure H} {dg : Measure G}
    {dh' : ∀ i, Measure (H' i)} {dg' : ∀ i, Measure (G' i)}
    [dh.IsHaarMeasure] [dg.IsHaarMeasure]
    [∀ i, (dh' i).IsHaarMeasure] [∀ i, (dg' i).IsHaarMeasure]
    (pg : (dg.restrict (A : Set G)).map p = Measure.pi dg')
    (qh : (dh.restrict (j ⁻¹' (A : Set G))).map q = Measure.pi dh')
    {f : ∀ i, G' i → ℂ} (hf : ∀ i, Continuous (f i))
    (hf' : ∀ i h g, f i (j' i h * g) = f i g) :
    ∫ g in leftSat j A, ∏ i, f i (p g i) ∂qHaar j dh dg =
      ∏ i, ∫ g, f i g ∂qHaar (j' i) (dh' i) (dg' i) := by
  let k := MonoidHom.piMap j'
  have hk : IsClosedEmbedding k := IsClosedEmbedding.piMap hj'
  let F (x : ∀ i, G' i) := ∏ i, f i (x i)
  have hF : Continuous F := continuous_finsetProd _ fun i _ => (hf i).comp (continuous_apply i)
  have he : QEquivariant k F := qEquivariant_iff.mpr
    (fun h g => Finset.prod_congr rfl fun i _ => hf' i (h i) (g i))
  have : dh.IsMulRightInvariant := Unimodular.right _
  have : (Measure.pi dh').IsMulRightInvariant := Unimodular.right _
  have h := isQHaar_map_restrict (isQHaar_qHaar hj dh dg)
    hj.continuous.measurable hk.continuous.measurable p q compat hp hq
    A hA.measurableSet (isOpen_leftSat j hA).measurableSet pg qh
  have hπ := IsQHaar.pi (fun i => isQHaar_qHaar (hj' i) (dh' i) (dg' i))
    (fun i => (hj' i).continuous.measurable)
  exact (hπ.subst h hk hp hF.stronglyMeasurable he).integral_eq.symm.trans
    (integral_fintype_prod_eq_prod f)

end Truncation

section Euler

open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

private def box (n : ℕ) (S : Finset (Place F)) : Set (MGL n (Adele F)) :=
  leftSat (unip n (Adele F)).subtype (goodOutside n S)

variable {W : MGL n (Adele F) → ℂ} {w : ∀ v : Place F, MGL n v.Comp → ℂ} {c : ℂ}

private theorem subgroup_secondCountable {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (H : Subgroup G) : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology (H : Set G))

attribute [local instance] subgroup_secondCountable

private theorem Projects.integral {S : Finset (Place F)} (h : Projects n S)
    (hc : ∀ v, Continuous (w v))
    (hu : ∀ v (u : unip n v.Comp) g, w v (u.val * g) = w v g) :
    ∫ g in box n S, ∏ v : S, w v (eval v.val g) ∂unipAdelQ n F =
      ∏ v : S, ∫ g, w v g ∂unipLocalQ n v.val.Comp := by
  have hp : Continuous (projG n S) := continuous_pi (fun _ => continuous_eval _)
  have hq : Continuous (projU n S) := continuous_pi (fun v =>
    continuous_induced_rng.mpr ((continuous_eval v.val).comp continuous_subtype_val))
  exact integral_restrict_pi (j := (unip n (Adele F)).subtype)
    (j' := fun v : S => (unip n v.val.Comp).subtype)
    isClosed_unip.isClosedEmbedding_subtypeVal
    (fun _ => isClosed_unip.isClosedEmbedding_subtypeVal)
    hp.measurable hq.measurable (fun _ => rfl) h.isOpen h.map_G h.map_U
    (fun v => hc v) (fun v => hu v)

private theorem outside {ι : Type*} {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ S : Finset ι in atTop, ∀ i ∉ S, P i := by
  have hf : {i | ¬ P i}.Finite := h
  filter_upwards [eventually_ge_atTop hf.toFinset] with S hS i hi
  exact of_not_not (fun hn => hi (hS (hf.mem_toFinset.mpr hn)))

private theorem factor_box (hw : Factored W w c)
    (hu : ∀ v (u : unip n v.Comp) g, w v (u.val * g) = w v g) :
    ∀ᶠ S in atTop, ∀ g ∈ box n S, W g = c * ∏ v : S, w v (eval v.val g) := by
  filter_upwards [outside hw.normalized] with S hS g hg
  obtain ⟨u, huk⟩ := hg
  have he (v) (hv : v ∉ S) : w v (eval v g) = 1 := by
    rw [← hu v (evalU n v u)]
    apply hS v hv
    change eval v u.val * eval v g ∈ _
    rw [← map_mul]
    exact huk v hv
  rw [hw.eq, finprod_eq_prod_of_mulSupport_subset _ (s := S)]
  · exact congrArg (c * ·) (S.prod_attach _).symm
  · exact fun v hv => of_not_not (fun hn => hv (he v hn))

theorem Factored.euler_integral [Projection F]
    (hw : Factored W w c)
    (hu : ∀ v (u : unip n v.Comp) g, w v (u.val * g) = w v g)
    (hi : Integrable W (unipAdelQ n F))
    {z : ℂ} (hz : HasProd (fun v => ∫ g, w v g ∂unipLocalQ n v.Comp) z) :
    ∫ g, W g ∂unipAdelQ n F = c * z := by
  have hm : ∀ᶠ S : Finset (Place F) in atTop, MeasurableSet (box n S) := by
    filter_upwards [Projection.projects n] with _ h
    exact (isOpen_leftSat _ h.isOpen).measurableSet

  have ht : Tendsto (fun S => ∫ g, (box n S).indicator W g ∂unipAdelQ n F) atTop
      (nhds (∫ g, W g ∂unipAdelQ n F)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun g => ‖W g‖)
      (hm.mono (fun _ h => hi.1.indicator h))
      (Eventually.of_forall (fun _ => Eventually.of_forall (fun _ =>
        norm_indicator_le_norm_self _ _))) hi.norm ?_
    refine Eventually.of_forall (fun g => tendsto_const_nhds.congr' ?_)
    filter_upwards [outside (eventually_maxK g)] with S hS
    have : g ∈ box n S := subset_leftSat _ _ hS
    exact (Set.indicator_of_mem this _).symm

  have ht' : Tendsto (fun S => ∏ v ∈ S, ∫ g, w v g ∂unipLocalQ n v.Comp)
      atTop (nhds z) := hz
  refine tendsto_nhds_unique ht ((ht'.const_mul c).congr' ?_)
  filter_upwards [Projection.projects n, hm, factor_box hw hu] with S h hm hf
  rw [integral_indicator hm, setIntegral_congr_fun hm hf, integral_const_mul,
    h.integral hw.continuous hu]
  exact congrArg (c * ·) (S.prod_attach _).symm

end Euler

theorem integralFactorization_of_projection
    (F : Type) [Field F] [NumberField F] [Projection F] :
    IntegralFactorization F where
  eq b _ _ _ _ _ _ hw hw' _ hwv hw'v _ hΦ _ hi _ hz :=
    (Factored.bFn b hw hw' hΦ _).euler_integral
      (fun v => bFn_invariant b (hwv v) (hw'v v) _ _) hi hz

end OAI.NumberTheory.Langlands.RS
