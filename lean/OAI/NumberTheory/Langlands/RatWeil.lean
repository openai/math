module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import OAI.NumberTheory.Langlands.KernelDefs
public import OAI.NumberTheory.Langlands.ContactSlice
public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.MotionArtin
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
public import OAI.NumberTheory.Langlands.SliceHaar
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.SecondCountable
import OAI.NumberTheory.Langlands.LocalWeil.Topology

/-! Finite measures are determined by a directed separating family. -/

public section
namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.InnerRegular] [ν.InnerRegular]

theorem measure_ext_directed {ι : Type*} [Nonempty ι] {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    (f : ∀ i, X → Y i) (hc : ∀ i, Continuous (f i))
    (hsep : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (hd : Directed (· ⊆ ·) (fun i => {p : X × X | f i p.1 ≠ f i p.2}))
    (he : ∀ i, μ.map (f i) = ν.map (f i)) :
    μ = ν := by
  apply Measure.eq_of_le_of_isProbabilityMeasure
  refine Measure.le_iff.mpr (fun s hs => ?_)
  by_contra! hl
  obtain ⟨A,hA,cA,hlA⟩ := hs.exists_lt_isCompact hl
  have hlB : 1 - μ A < ν sᶜ := by
    rw [measure_compl hs (by finiteness), measure_univ]
    by_contra! hh
    have : 1 - (1 - μ A) ≤ 1 - (1 - ν s) := by gcongr
    rw [ENNReal.sub_sub_cancel (by simp) prob_le_one,
      ENNReal.sub_sub_cancel (by simp) prob_le_one] at this
    exact hlA.not_ge this
  obtain ⟨B,hB,cB,hlB⟩ := hs.compl.exists_lt_isCompact hlB
  obtain ⟨i,hi⟩ := (cA.prod cB).elim_directed_cover _
    (fun i => isOpen_ne_fun ((hc i).comp continuous_fst) ((hc i).comp continuous_snd)) (by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      obtain ⟨i,hi⟩ := not_forall.mp (mt (hsep x y) (by rintro rfl; exact hB hy (hA hx)))
      exact mem_iUnion.mpr ⟨i,hi⟩) hd
  let t := f i '' A
  have ht : MeasurableSet t := (cA.image (hc i)).measurableSet
  have hm : μ A ≤ ν (f i ⁻¹' t) := by
    rw [← Measure.map_apply (hc i).measurable ht, ← he,
        Measure.map_apply (hc i).measurable ht]
    exact measure_mono (subset_preimage_image _ _)
  refine hlB.not_ge (le_trans (measure_mono (t := (f i ⁻¹' t)ᶜ) ?_) ?_)
  · rintro y hy ⟨x,hx,hxy⟩
    exact hi (a := (x,y)) ⟨hx,hy⟩ hxy
  · rw [measure_compl ((hc i).measurable ht) (by finiteness), measure_univ]
    gcongr

end OAI.NumberTheory.Langlands
end

/-! Uniform finite images characterize the Haar slice. -/

namespace OAI.NumberTheory.Langlands.WeilDegree

open MeasureTheory.Langlands

open _root_.MeasureTheory Set
open scoped ENNReal

variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]

private theorem atom_le {μ ν : Measure Y} (h : ∀ y, μ {y} ≤ ν {y}) :
    μ ≤ ν := by
  intro s
  have hd : Pairwise (Function.onFun Disjoint (fun y : s => ({y.1} : Set Y))) :=
    fun _ _ h => disjoint_singleton.mpr (Subtype.val_injective.ne h)
  rw [show s = ⋃ y : s, {y.1} by ext; simp, measure_iUnion hd (fun _ => measurableSet_singleton _),
    measure_iUnion hd (fun _ => measurableSet_singleton _)]
  exact ENNReal.tsum_le_tsum (fun y => h y)

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
    [MeasurableSpace W] [BorelSpace W] [Group Y]

omit [Finite Y] in
private theorem atom_const (j : ℤ) {f : W →* Y} (hf : Measurable f)
    (x : W) (hx : deg x = j) :
    ((degHaar W j).map f) {f x} =
      ((degHaar W j).map f) {f (frob W ^ j)} := by
  simp only [degHaar, Measure.map_apply hf (measurableSet_singleton _),
    Measure.map_apply (measurable_const_mul _) (hf (measurableSet_singleton _))]
  have hz : (frob W ^ j)⁻¹ * x ∈ inertia W := by simp [deg_mul, hx]
  conv_lhs => rw [← map_mul_right_subHaar hz]
  rw [Measure.map_apply (measurable_mul_const _)
      (measurable_const_mul _ (hf (measurableSet_singleton _)))]
  congr 1
  ext w
  rw [mem_preimage, mem_preimage, mem_preimage, mem_singleton_iff,
      mem_preimage, mem_preimage, mem_singleton_iff, ← mul_assoc, map_mul]
  simpa only [← map_mul, mul_inv_cancel_left] using
    (mul_left_inj (b := f (frob W ^ j * w)) (c := f (frob W ^ j))
      (a := f ((frob W ^ j)⁻¹ * x)))

omit [Finite Y] [Group Y] in
private theorem atom_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → Y} (hf : Measurable f)
    {s : Set X} (hs : ∀ᵐ x ∂μ, x ∈ s) {y} (hy : y ∉ f '' s) :
    μ.map f {y} = 0 := by
  rw [Measure.map_apply hf (measurableSet_singleton _), ← compl_mem_ae_iff]
  filter_upwards [hs] with x hx
  exact fun he => hy ⟨x,hx,he⟩

public theorem map_degHaar_eq_of_uniform [T2Space W] {μ : Measure W} [IsProbabilityMeasure μ]
    {j : ℤ} (hd : ∀ᵐ x ∂μ, deg x = j) {f : W →* Y} (hf : Measurable f)
    {c : ℝ≥0∞} (h : ∀ x : W, deg x = j → μ.map f {f x} = c) :
    (degHaar W j).map f = μ.map f := by
  have : IsProbabilityMeasure (degHaar W j) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff
      (μ := degHaar W j) hf.aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hf.aemeasurable).mpr inferInstance
  have dh : ∀ᵐ w ∂degHaar W j, deg w = j := by
    rw [degHaar, ae_map_iff (measurable_const_mul _).aemeasurable]
    · filter_upwards [ae_subHaar (inertia W)] with x hx
      simpa [deg_mul] using (mem_inertia W).mp hx
    exact measurableSet_eq_fun continuous_deg.measurable measurable_const
  rcases le_total (((degHaar W j).map f) {f (frob W ^ j)}) c with h1 | h2
  · apply Measure.eq_of_le_of_isProbabilityMeasure
    apply atom_le
    intro y
    by_cases hy : y ∈ f '' {x | deg x = j}
    · obtain ⟨x,hx,rfl⟩ := hy
      rw [atom_const _ hf _ hx, h x hx]
      exact h1
    · rw [atom_zero hf dh hy]; exact zero_le
  · symm
    apply Measure.eq_of_le_of_isProbabilityMeasure
    apply atom_le
    intro y
    by_cases hy : y ∈ f '' {x | deg x = j}
    · obtain ⟨x,hx,rfl⟩ := hy
      rw [atom_const _ hf _ hx, h x hx]
      exact h2
    · rw [atom_zero hf hd hy]; exact zero_le

end OAI.NumberTheory.Langlands.WeilDegree

/-! Rational slices before Haar identification. -/

public section
namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set TimeGroup

lemma Place.degree_rat (v : Place ℚ) : absDegree v.Comp = 1 := by
  apply absDegree_eq_one_of_dense
  change DenseRange (Rat.castHom _)
  rw [Subsingleton.elim (Rat.castHom _) (algebraMap ℚ v.Comp)]
  exact v.denseRange

namespace Prolong

open Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

theorem fieldContact_rat {v : Place ℚ} (P : Prolong K (.id ℚ) v) :
    P.fieldContact.map (ZF.subtype K (.id ℚ)) = P.pt.contact := by
  rw [P.fieldContact_eq, v.degree_rat, one_smul,
    (ZF.subtype_isOpenEmbedding _ _).measurableEmbedding.map_comap,
    (ZF.subtype_surjective K (.id ℚ)).range_eq, Measure.restrict_univ]

variable {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v) (j : ℕ+)

theorem smul_primeSlice_rat :
    ENNReal.ofReal v.logNorm • (P.primeSlice j).map (ZF.subtype K _ ∘ Subtype.val) =
      P.pt.contact.restrict {z | z.1.toAdd = primeTimeK (v, j)} := by
  have hi := (ZF.subtype_isOpenEmbedding K (.id ℚ)).measurableEmbedding
  rw [← P.fieldContact_rat, hi.restrict_map, ← Measure.map_map hi.measurable measurable_subtype_coe,
    ← Measure.map_smul _ (by fun_prop), P.smul_map_primeSlice]
  rfl

theorem prob_primeSlice_rat [ContactMarginal K] :
    IsProbabilityMeasure (P.primeSlice j) := by
  let t := primeTimeK (v, j)
  have ht : 0 < t := mul_pos (by exact_mod_cast j.pos) v.logNorm_pos
  have hg : t ∈ grid v.logNorm := by
    rw [grid, ite_eq_right v.logNorm_pos.ne']
    exact ⟨(j : ℕ), by simp [t, primeTimeK]⟩
  have he := congrArg (fun μ : Measure ℝ => μ {t}) (ContactMarginal.positive P.pt)
  rw [PlacePt.rational, P.place, show (Place.finite v).period = v.logNorm from rfl,
      positiveMarginal_pos v.logNorm_pos,
      Measure.restrict_apply (measurableSet_singleton _),
      Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr (mem_Ioi.mpr ht)),
      Measure.map_apply continuous_fst.toAdd.measurable (measurableSet_singleton _),
      Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr hg), Measure.count_singleton] at he
  have hm := congrArg (fun μ : Measure (TimeGroup K) => μ univ) (P.smul_primeSlice_rat j)
  rw [Measure.smul_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] at hm
  exact ⟨ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr v.logNorm_pos).ne' (by finiteness)
    |>.mp (hm.trans he)⟩

end Prolong
end OAI.NumberTheory.Langlands
end

/-! Uniform positive-time atoms at Artin levels imply rational Haar. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Prolong

open _root_.MeasureTheory Set TimeGroup WeilDegree
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [StabProjection K]

public theorem deg_toWeil_eq_iff {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : FinPlace F} (P : Prolong K ι v) (j : ℕ+) (x : P.D) :
    deg (P.toWeil x) = (j : ℕ) ↔ tau P.D x = primeTimeK (v,j) := by
  change _ ↔ (P.time x).toAdd = _ * v.logNorm
  rw [← P.ntime_toWeil, LocalWeil.ntime_apply_na, FinPlace.resCard_comp,
    ← LocalWeil.deg_eq]
  change _ ↔ _ * v.logNorm = _
  rw [mul_left_inj' v.logNorm_pos.ne']
  norm_cast

variable {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v) (j : ℕ+) (F : GField)

omit [StabProjection K] in
def π : LocalWeil v.Comp →ₜ* F.G :=
  ContinuousMonoidHom.comp ⟨F.proj, F.continuous_proj⟩
    (P.loc.galMap.comp (LocalWeil.toGalois _))

def inc (z : P.D) := ZF.subtype K (.id ℚ) z

theorem π_toWeil (z : P.D) :
    π P F (P.toWeil z) = GalCompact.artin K F (inc P z).2 := by
  change F.proj (P.loc.galMap (LocalWeil.toGalois _ _)) =
    F.proj (TimeGroup.gal K (ZF.subtype K _ z.1))
  rw [P.toGalois_toWeil, P.galMap_toGal, ← ZF.galMap_gal, ClosureHom.id_galMap_apply]

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

theorem atom_π (y : F.G) :
    ENNReal.ofReal v.logNorm * (((P.primeSlice j).map P.toWeil).map (π P F)) {y} =
      P.pt.contactOn (GalCompact.artin K F) {(Multiplicative.ofAdd (primeTimeK (v,j)), y)} := by
  rw [Measure.map_apply (map_continuous _).measurable (measurableSet_singleton _),
      Measure.map_apply (map_continuous _).measurable
        ((map_continuous _).measurable (measurableSet_singleton _))]
  let s : Set (TimeGroup K) := {z | GalCompact.artin K F z.2 = y}
  have hs : MeasurableSet s := measurableSet_eq_fun (by fun_prop) measurable_const
  have he : P.toWeil ⁻¹' (π P F ⁻¹' {y}) = (ZF.subtype K _ ∘ Subtype.val) ⁻¹' s := by
    ext z
    change π P F (P.toWeil z) = y ↔ _
    rw [π_toWeil]
    rfl
  rw [he, ← Measure.map_apply (by fun_prop) hs, ← smul_eq_mul, ← Measure.smul_apply,
    P.smul_primeSlice_rat, Measure.restrict_apply hs, PlacePt.contactOn,
    mapOffOne_apply (by fun_prop) (measurableSet_singleton _)]
  · congr 1
    ext z
    change (_ = y ∧ _) ↔ ((z.1, _) : TimeGroup F.G) = _
    rw [Prod.mk.injEq, and_comm]
    rfl
  · intro h
    have hp : 0 < primeTimeK (v,j) := mul_pos (by exact_mod_cast j.pos) v.logNorm_pos
    exact hp.ne (congrArg (fun z => z.1.toAdd) h)

theorem atom_pos (x : LocalWeil v.Comp) (hx : deg x = (j : ℕ)) :
    0 < (((P.primeSlice j).map P.toWeil).map (π P F)) {π P F x} := by
  obtain ⟨z,rfl⟩ := P.toWeil_surjective x
  rw [Measure.map_map (map_continuous _).measurable (map_continuous _).measurable,
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have hz : z ∈ (P.primeSlice j).support := by
    rw [P.support_primeSlice]
    exact (P.deg_toWeil_eq_iff j z).mp hx
  rw [Measure.mem_support_iff_forall] at hz
  exact hz _
    ((isOpen_discrete _).preimage (by fun_prop) |>.mem_nhds (by rfl))

public theorem rational_haar [ContactMarginal K]
    (sep : ∀ a b : AbsGal ℚ, (∀ F : GField, F.proj a = F.proj b) → a = b)
    (join : ∀ E F : GField, ∃ L, E ≤ L ∧ F ≤ L)
    (unif : ∀ F : GField, ∃ c : ℝ≥0∞, ∀ y : F.G,
      let m := P.pt.contactOn (GalCompact.artin K F)
        {(Multiplicative.ofAdd (primeTimeK (v,j)), y)}
      0 < m → m = c) :
    (P.primeSlice j).map P.toWeil = degHaar _ (j : ℕ) := by
  have := P.prob_primeSlice_rat j
  have : IsProbabilityMeasure ((P.primeSlice j).map P.toWeil) :=
    (Measure.isProbabilityMeasure_map_iff
        (map_continuous _).measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (degHaar (LocalWeil v.Comp) (j : ℕ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr inferInstance
  refine measure_ext_directed (fun F => ⇑(π P F)) (fun _ => map_continuous _) ?_ ?_ ?_
  · intro x y he
    apply LocalWeil.injective_toGalois _
    apply P.galMap_loc_injective
    exact sep _ _ he
  · have hs (E F : GField) (h : E ≤ F) (x y : LocalWeil v.Comp)
        (he : π P F x = π P F y) : π P E x = π P E y := by
      change F.proj _ = F.proj _ at he
      simpa only [GField.res_proj] using! congrArg (GField.res h) he
    intro E F
    obtain ⟨L,hE,hF⟩ := join E F
    exact ⟨L,fun _ => mt (hs E L hE _ _),fun _ => mt (hs F L hF _ _)⟩
  · intro F
    obtain ⟨c,hc⟩ := unif F
    symm
    refine map_degHaar_eq_of_uniform (f := (π P F).toMonoidHom) ?_
      (map_continuous (π P F)).measurable (c := (ENNReal.ofReal v.logNorm)⁻¹ * c) ?_
    · rw [ae_map_iff (map_continuous _).measurable.aemeasurable
          (measurableSet_eq_fun continuous_deg.measurable measurable_const)]
      exact (P.ae_tau_primeSlice j).mono (fun z => (P.deg_toWeil_eq_iff j z).mpr)
    · intro x hx
      have hp := ENNReal.ofReal_pos.mpr v.logNorm_pos
      change (((P.primeSlice j).map P.toWeil).map (π P F)) {π P F x} = _
      apply (ENNReal.mul_right_inj hp.ne' (by finiteness)).mp
      rw [← mul_assoc, ENNReal.mul_inv_cancel hp.ne' (by finiteness), one_mul, atom_π]
      apply hc
      rw [← atom_π]
      exact pos_iff_ne_zero.mpr (mul_ne_zero hp.ne' (atom_pos P j F x hx).ne')

end OAI.NumberTheory.Langlands.Prolong
end
