module

public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Petersson
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.ModularForms.Bounds
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous

/-! # Integration, fundamental domains, and the Petersson product

We use honest (measurable) orbit representatives at a torsion-free
level; the extra condition in `SiegelDomain` is for growth control.
For level independence we prove a reusable abstract unfolding lemma,
`unfold_tile`. This file proves the interfaces of `Petersson`.
-/

@[expose] public section
noncomputable section

open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin

open MeasureTheory Set
open scoped NNReal Pointwise

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set ℍ}

private abbrev wt (z : ℍ) : ℝ≥0 := (1 / NNReal.mk z.im z.im_pos.le) ^ 2

private lemma wt_measurable : Measurable wt :=
  have h : Measurable (fun z : ℍ => NNReal.mk z.im z.im_pos.le) :=
    (continuous_im.subtype_mk _).measurable
  (measurable_const.div h).pow_const 2

private lemma wt_cancel (z : ℍ) (a : E) : wt z • z.im ^ 2 • a = a := by
  rw [NNReal.smul_def, smul_smul]
  simp [wt, z.im_ne_zero]

lemma coe_preserving (s : Set ℍ) : MeasurePreserving UpperHalfPlane.coe
    ((volume.comap UpperHalfPlane.coe).restrict s)
    (volume.restrict (UpperHalfPlane.coe '' s)) := by
  have h : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, measurableEmbedding_coe.map_comap _⟩
  simpa only [Measure.restrict_restrict' measurableEmbedding_coe.measurableSet_range,
      inter_eq_self_of_subset_left (image_subset_range ..)] using
    h.restrict_image_emb measurableEmbedding_coe s

lemma coe_integrableOn_iff (hs : MeasurableSet s) (f : ℂ → E) :
    IntegrableOn (fun z : ℍ => z.im ^ 2 • f z) s ↔ IntegrableOn f (UpperHalfPlane.coe '' s) := by
  rw [IntegrableOn, volume_def, restrict_withDensity hs,
    integrable_withDensity_iff_integrable_smul wt_measurable]
  simp_rw [wt_cancel]
  exact (coe_preserving s).integrable_comp_emb measurableEmbedding_coe

lemma coe_setIntegral (hs : MeasurableSet s) (f : ℂ → E) :
    ∫ z : ℍ in s, z.im ^ 2 • f z = ∫ z in UpperHalfPlane.coe '' s, f z := by
  rw [volume_def, restrict_withDensity hs,
    integral_withDensity_eq_integral_smul wt_measurable]
  simp_rw [wt_cancel]
  exact (coe_preserving s).integral_comp measurableEmbedding_coe f

def xy (z : ℍ) : ℝ × ℝ := (z.re, z.im)

lemma xy_integrableOn_iff (hs : MeasurableSet s) (f : ℝ × ℝ → E) :
    IntegrableOn (fun z : ℍ => z.im ^ 2 • f (xy z)) s ↔ IntegrableOn f (xy '' s) := by
  refine (coe_integrableOn_iff hs (f ∘ Complex.measurableEquivRealProd)).trans ?_
  have h := Complex.measurableEquivRealProd.measurableEmbedding
  have mp := Complex.volume_preserving_equiv_real_prod.restrict_image_emb h (UpperHalfPlane.coe '' s)
  rw [image_image] at mp
  exact mp.integrable_comp_emb h

lemma xy_setIntegral (hs : MeasurableSet s) (f : ℝ × ℝ → E) :
    ∫ z : ℍ in s, z.im ^ 2 • f (xy z) = ∫ p in xy '' s, f p := by
  refine (coe_setIntegral hs (f ∘ Complex.measurableEquivRealProd)).trans ?_
  have h := Complex.measurableEquivRealProd.measurableEmbedding
  have mp := Complex.volume_preserving_equiv_real_prod.restrict_image_emb h (UpperHalfPlane.coe '' s)
  rw [image_image] at mp
  exact mp.integral_comp h f

end Coordinates

open ModularGroup

lemma volume_fd_lt_top : volume fd < ⊤ := by
  have sy : xy '' fd ⊆ Icc (-1/2) (1/2) ×ˢ Ioi (1/2) := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨?_,?_⟩
    · rw [neg_div]
      exact abs_le.mp hz.2
    · change 1/2 < z.im
      nlinarith [three_le_four_mul_im_sq_of_mem_fd hz, z.im_pos]
  have hy : IntegrableOn (fun y : ℝ => (y^2)⁻¹) (Ioi (1/2)) := by
    simpa only [Real.rpow_intCast, zpow_neg, zpow_ofNat] using
      integrableOn_Ioi_rpow_of_lt (a := ↑(-2:ℤ)) (c := 1/2) (by norm_num) (by norm_num)
  have h : IntegrableOn (fun p : ℝ × ℝ => (p.2^2)⁻¹) (Icc (-1/2) (1/2) ×ˢ Ioi (1/2)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hy.comp_snd _
  have := (xy_integrableOn_iff isClosed_fd.measurableSet _).mpr (h.mono_set sy)
  simpa [xy, mul_inv_cancel₀, im_ne_zero, integrableOn_const] using this

scoped instance : (volume : Measure ℍ).IsOpenPosMeasure := by
  have : (volume.comap UpperHalfPlane.coe).IsOpenPosMeasure := by
    refine ⟨fun U hU hn => ?_⟩
    rw [measurableEmbedding_coe.comap_apply]
    exact ((isOpenEmbedding_coe.isOpenMap _ hU).measure_pos volume (hn.image _)).ne'
  have h : volume.comap UpperHalfPlane.coe ≪ volume := by
    refine withDensity_absolutelyContinuous' wt_measurable.coe_nnreal_ennreal.aemeasurable
      (.of_forall fun z => ?_)
    have t : NNReal.mk z.im z.im_pos.le ≠ 0 := NNReal.ne_iff.mp z.im_ne_zero
    exact ENNReal.coe_ne_zero.mpr (pow_ne_zero _ (div_ne_zero one_ne_zero t))
  exact h.isOpenPosMeasure

scoped instance : SMulInvariantMeasure SL(2, ℤ) ℍ volume :=
  ⟨fun g _ hs =>
    SMulInvariantMeasure.measure_preimage_smul (g : GL (Fin 2) ℝ) hs⟩

scoped instance : ContinuousConstSMul SL(2, ℤ) ℍ :=
  ⟨fun g => continuous_const_smul (g : GL (Fin 2) ℝ)⟩

scoped instance : Countable SL(2, ℤ) := by
  unfold Matrix.SpecialLinearGroup Matrix
  infer_instance

/-- A measurable fundamental domain inside any measurable set meeting
all orbits. -/
lemma exact_tile (G X : Type*) [Group G] [Countable G] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] [T2Space X]
    [LocallyCompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [ProperlyDiscontinuousSMul G X] (free : ∀ g : G, ∀ x : X, g • x = x → g = 1)
    (s : Set X) (hs : MeasurableSet s) (meet : ∀ x : X, ∃ g : G, g • x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x : X, ∃! g : G, g • x ∈ t := by
  classical
  choose U hU drop using ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G (T := X)
  obtain ⟨a, cover⟩ := isLindelof_univ.indexed_countable_subcover (fun x => interior (U x))
    (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  let v n := s ∩ interior (U (a n))
  have mv (n) : MeasurableSet (v n) := hs.inter isOpen_interior.measurableSet
  refine ⟨⋃ n, v n \ (⋃ m < n, ⋃ g : G, (g • ·) ⁻¹' v m),
    iUnion_subset fun _ _ h => h.1.1, ?_, ?_⟩
  · exact .iUnion fun n => (mv n).diff (.iUnion fun m => .iUnion fun _ =>
      .iUnion fun g => (mv m).preimage (measurable_const_smul g))
  intro x
  have h : ∃ n, ∃ g : G, g • x ∈ v n := by
    obtain ⟨g,hg⟩ := meet x
    obtain ⟨n,hn⟩ := mem_iUnion.mp (cover (mem_univ (g • x)))
    exact ⟨n,g,hg,hn⟩
  obtain ⟨g,hg⟩ := Nat.find_spec h
  refine ⟨g, mem_iUnion.mpr ⟨_, hg, ?_⟩, ?_⟩
  · simp only [mem_iUnion, mem_preimage, not_exists]
    intro m hm k hk
    exact Nat.find_min h hm ⟨k*g, mul_smul k g x ▸ hk⟩
  · intro g' hg'
    obtain ⟨m,hm,hno⟩ := mem_iUnion.mp hg'
    have hle : Nat.find h ≤ m := Nat.find_min' h ⟨_, hm⟩
    rcases hle.eq_or_lt with rfl|hlt
    · have he := free (g' * g⁻¹) _ (drop (a (Nat.find h)) _
        ⟨_, ⟨_, interior_subset hg.2, by simp [mul_smul]⟩, interior_subset hm.2⟩)
      exact mul_inv_eq_one.mp he
    · refine (hno (mem_iUnion₂.mpr ⟨_, hlt, mem_iUnion.mpr ⟨g * g'⁻¹, ?_⟩⟩)).elim
      simpa only [mem_preimage, mul_smul, inv_smul_smul] using hg

lemma sl_mul_denom (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) * denom g z = g 0 0 * z + g 0 1 := by
  rw [← eq_div_iff (denom_ne_zero g z), denom_apply, coe_specialLinearGroup_apply]
  simp

lemma gamma1_free {M : ℕ} (hM : 5 ≤ M) {g : SL(2, ℤ)} (hg : g ∈ Gamma1 M)
    {z : ℍ} (hz : g • z = z) : g = 1 := by
  let j := denom g z
  have ji : j.im = g 1 0 * z.im := by simp [j, denom_apply]
  have jr : j.re = g 1 0 * z.re + g 1 1 := by simp [j, denom_apply]
  have jn : Complex.normSq j = 1 := by
    have := ModularGroup.im_smul_eq_div_normSq g z
    rw [hz, eq_div_iff (Complex.normSq_pos.mpr (denom_ne_zero g z)).ne'] at this
    exact mul_left_cancel₀ z.im_ne_zero (this.trans (mul_one _).symm)
  let t := g 0 0 + g 1 1
  have hf := sl_mul_denom g z
  rw [hz] at hf
  have ht : (t : ℝ) = 2*j.re := by
    have hi : z.re * j.im + z.im * j.re = g 0 0 * z.im := by
      simpa using congrArg Complex.im hf
    rw [ji,jr] at hi
    rw [jr, show t = g 0 0 + g 1 1 from rfl, Int.cast_add]
    apply mul_left_cancel₀ z.im_ne_zero
    linear_combination -hi
  rw [Complex.normSq_apply] at jn
  have ht2 : t = 2 := by
    have h1 : -2 ≤ t := by exact_mod_cast show (-2 : ℝ) ≤ t from by nlinarith only [jn,ht]
    have h2 : t ≤ 2 := by exact_mod_cast show (t : ℝ) ≤ 2 from by nlinarith only [jn,ht]
    have hd : (M : ℤ) ∣ 2 - t := by
      obtain ⟨ha,hb,-⟩ := (Gamma1_mem M g).mp hg
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      simp [t, ha, hb]; ring
    by_contra hne
    have := Int.le_of_dvd (show 0 < 2-t by omega) hd
    omega
  rw [ht2, Int.cast_ofNat] at ht
  have hc' : j.im = 0 := by rw [show j.re = 1 by linarith] at jn; nlinarith
  have c : g 1 0 = 0 := by simpa [ji,z.im_ne_zero] using hc'
  rw [jr,c] at ht
  have d : g 1 1 = 1 := by
    exact_mod_cast show (g 1 1 : ℝ) = 1 from by push_cast at ht; linarith
  have a : g 0 0 = 1 := by unfold t at ht2; omega
  have b : g 0 1 = 0 := by simpa [denom_apply, c,d,a] using hf.symm
  ext i k
  fin_cases i <;> fin_cases k <;> assumption

open Matrix

scoped instance : ProperlyDiscontinuousSMul SL(2, ℤ) ℍ := by
  have h : ProperlyDiscontinuousSMul 𝒮ℒ ℍ := inferInstance
  rw [Subgroup.properlyDiscontinuousSMul_iff] at h
  constructor
  intro K L hK hL
  have hi := SpecialLinearGroup.mapGL_injective (n := Fin 2) (R := ℤ) (S := ℝ)
  exact ((h hK hL).preimage hi.injOn).subset fun g hg => ⟨⟨_,rfl⟩, hg⟩

scoped instance (Γ : Subgroup SL(2, ℤ)) : ContinuousConstSMul Γ ℍ :=
  ⟨fun g => continuous_const_smul (g : SL(2, ℤ))⟩

lemma SiegelDomain.fundamental {Γ : Subgroup SL(2, ℤ)} (F : SiegelDomain Γ) :
    IsFundamentalDomain Γ F.carrier volume :=
  .mk' F.measurableSet.nullMeasurableSet F.unique

theorem exists_domain (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (free : ∀ g ∈ Γ, ∀ z : ℍ, g • z = z → g = 1) : Nonempty (SiegelDomain Γ) := by
  classical
  let S := Set.range (fun q : SL(2, ℤ) ⧸ Γ => q.out⁻¹)
  have hs : S.Finite := finite_range _
  let U := ⋃ g ∈ hs.toFinset, g • fd
  have meet (z : ℍ) : ∃ g : Γ, g • z ∈ U := by
    obtain ⟨g,hg⟩ := exists_smul_mem_fd z
    let q : SL(2, ℤ) ⧸ Γ := g
    refine ⟨⟨q.out⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq q)⟩, ?_⟩
    exact mem_iUnion₂.mpr ⟨_, hs.mem_toFinset.mpr ⟨q,rfl⟩, _, hg, (mul_smul ..).symm⟩
  have mU : MeasurableSet U :=
    .iUnion fun g => .iUnion fun _ => isClosed_fd.measurableSet.const_smul g
  obtain ⟨t,ht,mt,ut⟩ := exact_tile Γ ℍ
    (fun g z e => Subtype.ext (free g g.property z e)) U mU meet
  have fin : volume t < ⊤ := by
    apply (measure_mono ht).trans_lt
    exact measure_biUnion_lt_top hs.toFinset.finite_toSet
      fun g _ => (measure_smul volume g fd).trans_lt volume_fd_lt_top
  have fund : IsFundamentalDomain Γ t volume := .mk' mt.nullMeasurableSet ut
  exact ⟨t, mt, ut, ⟨_, ht⟩, fin,
    ENNReal.toReal_pos (fund.measure_ne_zero (NeZero.ne _)) fin.ne⟩

theorem domainSpec : DomainSpec where
  nonempty Γ _ _ hM h := exists_domain Γ fun _ hg _ hz => gamma1_free hM (h hg) hz

section Unfolding

/-- Unfold the integral of a series, written term-by-term. One checks
convergence on the small domain; the invariant function is integrable
on the possibly larger domain. The geometric hypothesis says an exact
union of translates tiles for the smaller symmetry group. -/
theorem unfold_tile
    (H : Subgroup SL(2, ℤ)) {s t : Set ℍ} (hs : MeasurableSet s)
    (ht : IsFundamentalDomain H t volume)
    {ι : Type*} [Countable ι] (g : ι → SL(2, ℤ))
    (tile : ∀ z : ℍ, ∃! p : ι × H, (g p.1)⁻¹ • (p.2 • z) ∈ s)
    (f : ℍ → ℂ) (inv : ∀ h : H, ∀ z, f (h • z) = f z)
    (hi : ∀ i, IntegrableOn (fun z => f (g i • z)) s)
    (hsum : Summable (fun i => ∫ z in s, ‖f (g i • z)‖)) :
    IntegrableOn f t ∧ HasSum (fun i => ∫ z in s, f (g i • z)) (∫ z in t, f z) := by
  let S i := g i • s
  have em (i z) : z ∈ S i ↔ (g i)⁻¹ • z ∈ s := by
    unfold S
    rw [← mem_inv_smul_set_iff, inv_inv]
  have ms (i) : MeasurableSet (S i) := hs.const_smul _
  have dj : Pairwise (Function.onFun Disjoint S) := by
    refine fun i j hij => disjoint_left.mpr fun z hi hj => hij ?_
    have e : (i, (1:H)) = (j,1) := (tile z).unique
      (by simpa only [one_smul, ← em])
      (by simpa only [one_smul, ← em])
    exact congr_arg Prod.fst e
  have hf : IsFundamentalDomain H (⋃ i, S i) volume := by
    refine .mk' (MeasurableSet.iUnion ms).nullMeasurableSet (fun z => ?_)
    obtain ⟨⟨i,h⟩,he,hu⟩ := tile z
    refine ⟨h, mem_iUnion.mpr ⟨_, (em ..).mpr he⟩, fun h' hh => ?_⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    exact congr_arg Prod.snd (hu (j,h') ((em ..).mp hj))
  have mp (i) := (measurePreserving_smul (g i) volume).restrict_image_emb
    (measurableEmbedding_const_smul _) s
  have hfint : IntegrableOn f (⋃ i, S i) := by
    apply integrableOn_iUnion_of_summable_integral_norm
    · exact fun i => ((mp i).integrable_comp_emb (measurableEmbedding_const_smul _)).mp (hi i)
    · exact hsum.congr fun i =>
        (mp i).integral_comp (measurableEmbedding_const_smul _) (fun z => ‖f z‖)
  refine ⟨(hf.integrableOn_iff ht inv).mp hfint, ?_⟩
  rw [ht.setIntegral_eq hf inv]
  exact (hasSum_integral_iUnion ms dj hfint).congr_fun fun i =>
    (mp i).integral_comp (measurableEmbedding_const_smul _) f

theorem tile_criterion {Γ H : Subgroup SL(2, ℤ)} (F : SiegelDomain Γ)
    {ι : Type*} (g : ι → SL(2, ℤ)) (a : SL(2, ℤ))
    (close : ∀ i, ∀ h ∈ H, (g i)⁻¹ * h * a ∈ Γ)
    (cosets : ∀ b ∈ Γ, ∃! i, g i * b * a⁻¹ ∈ H)
    (z : ℍ) : ∃! p : ι × H, (g p.1)⁻¹ • (p.2 • z) ∈ F.carrier := by
  obtain ⟨⟨b,hb⟩,hbz,hub⟩ := F.unique (a⁻¹ • z)
  obtain ⟨i,hi,hui⟩ := cosets b hb
  refine ⟨(i, ⟨_, hi⟩), ?_, ?_⟩
  · change (g i)⁻¹ • ((g i * b * a⁻¹) • z) ∈ _
    rw [mul_smul, mul_smul, inv_smul_smul]
    exact hbz
  · rintro ⟨j, h, hh⟩ hj
    have be : (g j)⁻¹ * h * a = b := by
      refine congr_arg Subtype.val (hub ⟨_, close j h hh⟩ ?_)
      change ((g j)⁻¹ * h * a) • _ ∈ _
      rw [mul_smul, smul_inv_smul, mul_smul]
      exact hj
    have he : g j * b * a⁻¹ = h := by rw [← be]; group
    have ji := hui j (show g j * b * a⁻¹ ∈ H from he.symm ▸ hh)
    subst j
    exact Prod.ext rfl (Subtype.ext he.symm)

end Unfolding

namespace SiegelDomain

variable {Γ H : Subgroup SL(2, ℤ)}

/-- Integral on passing to a subgroup. -/
theorem integral_subgroup [H.FiniteIndex] (h : H ≤ Γ) (F : SiegelDomain Γ) (T : SiegelDomain H)
    (f : ℍ → ℂ) (inv : ∀ g ∈ Γ, ∀ z, f (g • z) = f z) (hint : IntegrableOn f F.carrier) :
    IntegrableOn f T.carrier ∧
    (∫ z in T.carrier, f z) = H.relIndex Γ * (∫ z in F.carrier, f z) := by
  let g (q : Γ ⧸ H.subgroupOf Γ) : SL(2, ℤ) := (q.out : Γ)⁻¹
  have hg (q) : g q ∈ Γ := q.out.property |> Γ.inv_mem
  have u := unfold_tile H F.measurableSet T.fundamental g
    (tile_criterion F g 1 (by
      intro q x hx; rw [mul_one]; exact Γ.mul_mem (Γ.inv_mem (hg q)) (h hx)) (by
      intro b hb; simp only [inv_one, mul_one]
      let q : Γ ⧸ H.subgroupOf Γ := (⟨b,hb⟩ : Γ)
      refine ⟨q, ?_, fun r hr => ?_⟩
      · exact show q.out⁻¹ * ⟨b,hb⟩ ∈ H.subgroupOf Γ from QuotientGroup.eq.mp (Quotient.out_eq q)
      exact (Quotient.out_eq r).symm.trans (QuotientGroup.eq.mpr hr)))
    f (fun x => inv x (h x.property))
  simp_rw [fun q => inv (g q) (hg q)] at u
  let := Fintype.ofFinite (Γ ⧸ H.subgroupOf Γ)
  obtain ⟨ht,sum⟩ := u (fun _ => hint) (hasSum_fintype _).summable
  exact ⟨ht, by simpa [tsum_const, nsmul_eq_mul, Subgroup.relIndex, Subgroup.index]
    using sum.tsum_eq.symm⟩

instance (F : SiegelDomain Γ) : IsFiniteMeasure (volume.restrict F.carrier) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact F.finite⟩

theorem average_subgroup [H.FiniteIndex] (h : H ≤ Γ) (F : SiegelDomain Γ) (T : SiegelDomain H)
    (f : ℍ → ℂ) (inv : ∀ g ∈ Γ, ∀ z, f (g • z) = f z) (hint : IntegrableOn f F.carrier) :
    (∫ z in T.carrier, f z) / volume.real T.carrier =
      (∫ z in F.carrier, f z) / volume.real F.carrier := by
  have e := (F.integral_subgroup h T (fun _ => 1) (fun _ _ _ => rfl)
    (integrable_const _)).2
  simp only [setIntegral_const, Complex.real_smul, mul_one] at e
  rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr T.pos.ne')
      (Complex.ofReal_ne_zero.mpr F.pos.ne'),
    e, (F.integral_subgroup h T f inv hint).2]
  ring

end SiegelDomain

section Mean

theorem exists_refinement (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    ∃ H ≤ Γ, H.FiniteIndex ∧ Nonempty (SiegelDomain H) := by
  let := domainSpec
  exact ⟨Γ ⊓ Gamma1 5, inf_le_left, inferInstance, DomainSpec.nonempty _ le_rfl inf_le_right⟩

private def MeanGraph (f : ℍ → ℂ) (a : ℂ) : Prop :=
  ∃ Γ : Subgroup SL(2, ℤ), Γ.FiniteIndex ∧
    ∀ H : Subgroup SL(2, ℤ), ∀ [H.FiniteIndex], H ≤ Γ → ∀ T : SiegelDomain H,
      IntegrableOn f T.carrier ∧ (∫ z in T.carrier, f z) / volume.real T.carrier = a

private lemma MeanGraph.add {f g a b} (h : MeanGraph f a) (k : MeanGraph g b) :
    MeanGraph (f+g) (a+b) := by
  obtain ⟨Γ,i,h⟩ := h
  obtain ⟨Γ',i',k⟩ := k
  refine ⟨Γ ⊓ Γ', inferInstance, fun H _ l T => ?_⟩
  obtain ⟨hf,rfl⟩ := h H (l.trans inf_le_left) T
  obtain ⟨hg,rfl⟩ := k H (l.trans inf_le_right) T
  exact ⟨hf.add hg, by rw [integral_add' hf hg, add_div]⟩

private lemma MeanGraph.smul {f a} (c : ℂ) (h : MeanGraph f a) : MeanGraph (c • f) (c • a) := by
  obtain ⟨Γ,i,h⟩ := h
  refine ⟨Γ,i,fun H _ l T => ?_⟩
  obtain ⟨hf,rfl⟩ := h H l T
  exact ⟨hf.smul c, by simp [integral_const_mul, mul_div_assoc]⟩

private lemma MeanGraph.unique {f a b} (h : MeanGraph f a) (k : MeanGraph f b) : a = b := by
  obtain ⟨Γ,i,h⟩ := h
  obtain ⟨Γ',i',k⟩ := k
  obtain ⟨H,l,j,⟨T⟩⟩ := exists_refinement (Γ ⊓ Γ')
  exact (h H (l.trans inf_le_left) T).2.symm.trans (k H (l.trans inf_le_right) T).2

lemma complexMean_spec : ExtendsMean complexMean := by
  apply Classical.epsilon_spec
  let P : Submodule ℂ (ℍ → ℂ) := {
    carrier := {f | ∃ a, MeanGraph f a}
    zero_mem' := ⟨0, ⊤, inferInstance, fun _ _ _ _ => by simp [IntegrableOn]⟩
    add_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_, MeanGraph.add h k⟩
    smul_mem' := by rintro c _ ⟨_,h⟩; exact ⟨_, MeanGraph.smul c h⟩ }
  choose L h using (fun f : P => show ∃ a, MeanGraph f a from f.property)
  let l : P →ₗ[ℂ] ℂ := ⟨⟨L, fun f g => (h _).unique ((h f).add (h g))⟩,
    fun c f => (h _).unique ((h f).smul c)⟩
  obtain ⟨A,e⟩ := l.exists_extend
  refine ⟨A, ?_⟩
  rintro Γ _ F f hf ⟨C,hC⟩ hi
  have hint : IntegrableOn f F.carrier :=
    Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hC)
  have hv : MeanGraph f ((∫ z in F.carrier, f z) / volume.real F.carrier) :=
    ⟨Γ, inferInstance, fun _ _ le T =>
      ⟨(F.integral_subgroup le T f hi hint).1, F.average_subgroup le T f hi hint⟩⟩
  exact (LinearMap.congr_fun e ⟨f,_,hv⟩).trans ((h _).unique hv)

lemma symmetricMean_spec : ExtendsMean symmetricMean := by
  intro Γ _ F f hf hb hi
  have hc := complexMean_spec Γ F f hf hb hi
  have hc' := complexMean_spec Γ F (star f) hf.star (by simpa) (fun g hg z => congrArg star (hi g hg z))
  simp only [symmetricMean, LinearMap.coe_mk, AddHom.coe_mk, hc,hc', map_div₀,
    ← integral_conj, Pi.star_apply, Complex.conj_ofReal, Complex.star_def,
    starRingEnd_self_apply]
  ring

end Mean

section Conjugate

local notation "GR" => GL (Fin 2) ℝ
local notation "liftGL" => GeneralLinearGroup.map (Rat.castHom ℝ)

lemma index_conjGL (A : GL (Fin 2) ℚ) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    (conjGL Γ (liftGL A)).FiniteIndex := by
  have h := Subgroup.IsArithmetic.conj (Γ : Subgroup GR) A⁻¹
  rw [map_inv] at h
  exact Subgroup.IsArithmetic.finiteIndex_comap _

private lemma conj_domain {A : GR} {Γ Δ : Subgroup SL(2, ℤ)}
    (F : SiegelDomain (Γ ⊓ conjGL Δ A)) :
    IsFundamentalDomain (↥(Δ ⊓ conjGL Γ A⁻¹)) (A • F.carrier) volume := by
  refine .mk' (F.measurableSet.const_smul A).nullMeasurableSet (fun z => ?_)
  obtain ⟨⟨x,hx⟩,hxz,hu⟩ := F.unique (A⁻¹ • z)
  obtain ⟨y,hy,e⟩ := mem_conjGL.mp hx.2
  have hy' : y ∈ conjGL Γ A⁻¹ :=
    mem_conjGL.mpr ⟨x,hx.1,by rw [e]; group⟩
  refine ⟨⟨y,hy,hy'⟩, ⟨_,hxz, ?_⟩, ?_⟩
  · change A • ((x : GR) • _) = (y : GR) • z
    rw [e,mul_smul,mul_smul]
  rintro ⟨y',hy'⟩ ⟨w,hw,ew⟩
  change A • w = (y' : GR) • z at ew
  obtain ⟨x',hx',e'⟩ := mem_conjGL.mp hy'.2
  have e'' : (y' : GR) = A * x' * A⁻¹ := by rw [e']; group
  have xx : x' = x := by
    refine congr_arg Subtype.val (hu ⟨x',hx', mem_conjGL.mpr ⟨_,hy'.1,e''⟩⟩ ?_)
    change (x' : GR) • (A⁻¹ • z) ∈ F.carrier
    rw [e', mul_smul, inv_smul_smul, mul_smul, ← ew, inv_smul_smul]
    exact hw
  apply Subtype.ext
  exact SpecialLinearGroup.mapGL_injective (S := ℝ) (e''.trans (xx.symm ▸ e.symm))

lemma symmetricMean_comp (a : GL (Fin 2) ℚ) (G : Subgroup SL(2, ℤ)) [G.FiniteIndex]
    (f : ℍ → ℂ) (hc : Continuous f) (hb : ∃ C, ∀ z, ‖f z‖ ≤ C)
    (inv : ∀ g ∈ G, ∀ z, f (g • z) = f z) :
    symmetricMean (fun z => f (liftGL a • z)) = symmetricMean f := by
  let A := liftGL a
  let Γ := Gamma1 5
  let Δ := Γ ⊓ G
  let H := Γ ⊓ conjGL Δ A
  let K := Δ ⊓ conjGL Γ A⁻¹
  have : (conjGL Δ A).FiniteIndex := index_conjGL a Δ
  have : (conjGL Γ A⁻¹).FiniteIndex := by
    simpa only [map_inv] using index_conjGL a⁻¹ Γ
  let := domainSpec
  obtain ⟨F⟩ := DomainSpec.nonempty H le_rfl inf_le_left
  obtain ⟨T⟩ := DomainSpec.nonempty K le_rfl (inf_le_left.trans inf_le_left)
  have invK : ∀ g ∈ K, ∀ z, f (g • z) = f z := fun _ hg => inv _ hg.1.2
  have invH : ∀ g ∈ H, ∀ z, f (A • (g • z)) = f (A • z) := by
    intro g hg z
    obtain ⟨y,hy,e⟩ := mem_conjGL.mp hg.2
    convert inv y hy.2 (A • z) using 2
    change A • ((g : GR) • z) = (y : GR) • (A • z)
    rw [e,mul_smul,inv_smul_smul,mul_smul]
  obtain ⟨C,hC⟩ := hb
  rw [symmetricMean_spec K T f hc ⟨_,hC⟩ invK,
      symmetricMean_spec H F (fun z => f (A • z)) (hc.comp (continuous_const_smul _))
        ⟨C,fun _ => hC _⟩ invH]
  have ht : IsFundamentalDomain K (A • F.carrier) volume := conj_domain F
  have mp := (measurePreserving_smul A volume).restrict_image_emb
    (measurableEmbedding_const_smul _) F.carrier
  rw [T.fundamental.setIntegral_eq ht (fun g => invK _ g.property)]
  unfold Measure.real
  rw [T.fundamental.measure_eq ht,measure_smul]
  exact congrArg (· / _) (mp.integral_comp (measurableEmbedding_const_smul _) f)

end Conjugate

open ModularForm

local notation "GR" => GL (Fin 2) ℝ
local notation "liftGL" => GeneralLinearGroup.map (Rat.castHom ℝ)

lemma petersson_two_norm (f g : ℍ → ℂ) (z : ℍ) :
    ‖petersson 2 f g z‖ = ‖f z‖ * z.im * (‖g z‖ * z.im) := by
  simp [petersson, zpow_ofNat, abs_of_pos z.im_pos]
  ring

lemma petersson_two_self (f : ℍ → ℂ) (z : ℍ) :
    petersson 2 f f z = (((‖f z‖ * z.im)^2 : ℝ) : ℂ) := by
  simp [petersson, zpow_ofNat, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, mul_pow]

lemma slash_two_norm (f : ℍ → ℂ) (a : GR) (z : ℍ) :
    ‖(f ∣[(2:ℤ)] a) z‖ * z.im = ‖f (a • z)‖ * (a • z).im := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity), sq, sq, ← petersson_two_norm, petersson_slash]
  simp [petersson_two_norm]

lemma slash_two_cont {f : ℍ → ℂ} (hf : Continuous f) (a : GR) :
    Continuous (f ∣[(2:ℤ)] a) := by
  change Continuous (fun z => (f ∣[(2:ℤ)] a) z)
  simp_rw [slash_def]
  fun_prop (disch := simp [denom_ne_zero])

theorem boundedSpec : BoundedSpec where
  zero := ⟨continuous_zero, ⟨0, by simp⟩, ⊤, inferInstance, fun _ _ => SlashAction.zero_slash ..⟩
  add := by
    rintro f g ⟨cf,⟨C,hC⟩,Γ,i,hf⟩ ⟨cg,⟨D,hD⟩,Δ,j,hg⟩
    refine ⟨cf.add cg, ⟨C+D, fun z => ?_⟩, Γ ⊓ Δ, inferInstance, fun x hx => ?_⟩
    · exact (mul_le_mul_of_nonneg_right (norm_add_le ..) z.im_pos.le).trans
        ((add_mul ..).le.trans (add_le_add (hC z) (hD z)))
    · rw [SlashAction.add_slash, hf x hx.1, hg x hx.2]
  smul := by
    rintro f c ⟨cf,⟨C,hC⟩,Γ,i,hf⟩
    refine ⟨continuous_const.smul cf, ⟨‖c‖*C, fun z => ?_⟩, Γ,i,fun x hx => ?_⟩
    · rw [Pi.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _)
    · rw [SL_smul_slash, hf x hx]
  slash := by
    rintro f a ⟨cf,⟨C,hC⟩,Γ,i,hf⟩
    refine ⟨slash_two_cont cf _, ⟨C, fun z => (slash_two_norm ..).trans_le (hC _)⟩,
      conjGL Γ (liftGL a), index_conjGL .., fun x hx => ?_⟩
    obtain ⟨y,hy,e⟩ := mem_conjGL.mp hx
    rw [SL_slash, ← SlashAction.slash_mul, ← eq_mul_inv_iff_mul_eq.mp e,
        SlashAction.slash_mul, ← SL_slash, hf y hy]
  cusp := by
    intro Γ _ f
    obtain ⟨C,hC⟩ := CuspFormClass.exists_bound f
    refine ⟨(ModularFormClass.holo f).continuous, ⟨C,fun z => ?_⟩,
      Γ.comap (SpecialLinearGroup.mapGL ℝ), inferInstance, fun x hx => ?_⟩
    · apply (le_div_iff₀ z.im_pos).mp
      simpa using hC z
    · exact SlashInvariantFormClass.slash_action_eq f x hx

lemma petersson_bound {f g} (hf : BoundedAutomorphic f) (hg : BoundedAutomorphic g) :
    ∃ C, ∀ z, ‖petersson 2 f g z‖ ≤ C := by
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨D,hD⟩ := hg.bounded
  refine ⟨C*D, fun z => ?_⟩
  rw [petersson_two_norm]
  exact mul_le_mul (hC z) (hD z) (by positivity) ((by positivity : 0 ≤ ‖f z‖ * z.im).trans (hC z))

lemma petr_eq_integral {f g} (hf : BoundedAutomorphic f) (hg : BoundedAutomorphic g)
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (F : SiegelDomain Γ)
    (inv : ∀ x ∈ Γ, ∀ z, petersson 2 f g (x • z) = petersson 2 f g z) :
    IntegrableOn (petersson 2 f g) F.carrier ∧
    petr f g = (∫ z in F.carrier, petersson 2 f g z) / volume.real F.carrier := by
  have c := petersson_continuous 2 hf.continuous hg.continuous
  obtain ⟨C,hC⟩ := petersson_bound hf hg
  exact ⟨Integrable.of_bound c.aestronglyMeasurable C (.of_forall hC),
    symmetricMean_spec Γ F _ c ⟨C,hC⟩ inv⟩

open scoped ComplexOrder

lemma petr_pos {f} (hf : BoundedAutomorphic f) (hn : f ≠ 0) : 0 < petr f f := by
  obtain ⟨G,i,iv⟩ := hf.invariant
  obtain ⟨Γ,l,j,⟨F⟩⟩ := exists_refinement G
  have inv : ∀ x ∈ Γ, ∀ z, petersson 2 f f (x • z) = petersson 2 f f z := by
    intro x hx z; rw [← petersson_slash_SL, iv x (l hx)]
  obtain ⟨hi,e⟩ := petr_eq_integral hf hf F inv
  let p z := (‖f z‖ * z.im)^2
  have eq : petersson 2 f f = (fun z => (p z : ℂ)) := funext (petersson_two_self f)
  rw [eq] at inv hi
  rw [e, eq, integral_complex_ofReal, ← Complex.ofReal_div]
  suffices h : 0 < ∫ z in F.carrier, p z from by exact_mod_cast div_pos h F.pos
  have hint : IntegrableOn p F.carrier := hi.re
  apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun z => sq_nonneg _) hint).mpr
  have cp : Continuous p := (hf.continuous.norm.mul continuous_im).pow 2
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
  have zp : z ∈ Function.support p := pow_ne_zero _ (mul_ne_zero (norm_ne_zero_iff.mpr hz) z.im_ne_zero)
  have pos := cp.isOpen_support.measure_pos volume ⟨z,zp⟩
  refine pos_iff_ne_zero.mpr (fun h => pos.ne' (F.fundamental.measure_zero_of_invariant _ ?_ h))
  intro g
  ext y
  rw [← inv_inv g, mem_inv_smul_set_iff, Function.mem_support, Function.mem_support,
      show p (g⁻¹ • y) = p y from Complex.ofReal_injective (inv _ (g⁻¹).property y)]

private lemma symmetricMean_sigma (A : GR) (f : ℍ → ℂ) :
    symmetricMean (fun z => σ A (f z)) = σ A (symmetricMean f) := by
  unfold σ
  split
  · rfl
  · exact symmetricMean_star f

theorem petrSpec : PetrSpec where
  extendsMean := symmetricMean_spec
  pos := petr_pos
  nonneg := by
    intro f hf
    rcases eq_or_ne f 0 with rfl|hn
    · simp
    · exact (petr_pos hf hn).le
  slash := by
    intro f g hf hg a
    obtain ⟨Γ,i,if'⟩ := hf.invariant
    obtain ⟨Δ,j,ig⟩ := hg.invariant
    have h := symmetricMean_comp a (Γ ⊓ Δ) (petersson 2 f g)
      (petersson_continuous 2 hf.continuous hg.continuous) (petersson_bound hf hg) (by
        intro x hx z; rw [← petersson_slash_SL, if' _ hx.1, ig _ hx.2])
    rw [petr_apply, petr_apply, ← h, ← symmetricMean_sigma]
    exact congr_arg _ (funext fun z => by simp [petersson_slash])
  cusp_eq := by
    intro Γ H i j le F f g
    let := boundedSpec
    apply petr_eq_integral (BoundedSpec.cusp f) (BoundedSpec.cusp g) F
    intro x hx z
    rw [← petersson_slash_SL, SL_slash, SL_slash]
    have xG : (x : GR) ∈ (Γ : Subgroup GR) := ⟨_,le hx,rfl⟩
    rw [SlashInvariantFormClass.slash_action_eq f x xG, SlashInvariantFormClass.slash_action_eq g x xG]

theorem PetrSpec.assemblyStep : PetrSpec := petrSpec
theorem DomainSpec.assemblyStep : DomainSpec := domainSpec
theorem BoundedSpec.assemblyStep : BoundedSpec := boundedSpec

end OAI.NumberTheory.Transcendence.MixedTate.Rankin
