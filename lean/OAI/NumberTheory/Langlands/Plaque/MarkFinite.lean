module

public import OAI.NumberTheory.Langlands.Plaque.Geo.GeoPalette
public import OAI.NumberTheory.Langlands.Offset
public import OAI.NumberTheory.Langlands.Reduction
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.MGL.Maps
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Finitely many orbits

To cover the concrete label space by finitely many orbits, we can use
the reduction tail property. Most points (up to arbitrarily small measure)
have representatives with finite part in a fixed compact set. Thus one
compact set of labels, shifted by all offsets, is dense. It suffices
to cover that compact set by finitely many orbits; these are open.
-/

open MeasureTheory Set Filter Topology

namespace OAI.NumberTheory.Langlands.Plaque

open MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

private lemma finite_split (t : Multiplicative ℝ) : MGL.finite (split n F t) = 1 := by
  refine Subtype.ext (ext_eval ?_)
  intro v
  rw [Subgroup.coe_one,map_one]
  cases v with
  | finite v => exact (eval_finite _ v).trans (eval_split_finite v t)
  | infinite v => exact mem_finGL.mp (MGL.finite _).property v

lemma offset_of_finite (g : MGL n (Adele F)) :
    ∃ h : Offset n F, (Offset.adel h)⁻¹ • toAuto (MGL.finite g).val = toAuto g := by
  let f := MGL.finite g
  let g' := f.val⁻¹ * g
  have hf : MGL.finite (centered g') = 1 := by
    rw [centered_apply,map_mul,finite_split,one_mul,map_mul,map_inv,finite_coe_finGL]
    exact inv_mul_cancel f
  have e : ofArch (arch (centered g')) = centered g' := by
    simpa [hf] using ofArch_mul_finite (centered g')
  have one : logDet (ofArch (arch (centered g'))) = 1 := e.symm ▸ logDet_centered g'
  refine ⟨⟨_,one⟩,?_⟩
  rw [← toAuto_mul]
  change toAuto (f.val * ofArch (arch (centered g'))) = _
  rw [e,centered_apply,← mul_assoc,← (split_commute _ _).eq,mul_assoc,toAuto_split_mul]
  simp [g']

variable [ReductionTheory]

lemma dense_offsets (n : ℕ) (F : Type) [Field F] [NumberField F] [NeZero n] :
    ∃ C : Set (AutoSpace n F), IsCompact C ∧
      ∀ U : Set (AutoSpace n F), IsOpen U → U.Nonempty →
        ∃ d ∈ C, ∃ h : Offset n F, (Offset.adel h)⁻¹ • d ∈ U := by
  obtain ⟨K,hK,δ,hδ,M,_,le⟩ := ReductionTheory.tail n F
  refine ⟨_,hK.image (continuous_toAuto.comp continuous_subtype_val),?_⟩
  intro U ho hu
  have pos : 0 < spaceMeasure n F U := ho.measure_pos _ hu
  have lim : Tendsto (fun B : ℝ => ENNReal.ofReal (M * B ^ (-δ))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop hδ).const_mul M)
  obtain ⟨B,hB,lt⟩ := ((eventually_ge_atTop 1).and (lim.eventually (gt_mem_nhds pos))).exists
  by_contra no
  apply (le B hB).trans_lt lt |>.not_ge
  apply measure_mono
  rintro _ hx ⟨g,rfl,_,hg,_⟩
  obtain ⟨h,e⟩ := offset_of_finite g
  exact no ⟨_,⟨_,hg,rfl⟩,h,e.symm ▸ hx⟩

variable [NeZero n] {J : Type} [Group J] [MulAction Jᵐᵒᵖ (AutoSpace n F)]
  [TopologicalSpace J] [MeasurableSpace J]
  {G : Geo J (AutoSpace n F) (Offset n F)}

/-- The finiteness hypothesis of the palette theorem, for concrete labels. -/
public theorem Geo.OK.finiteClasses (ok : G.OK)
    (h : ∀ d g, G.shift d g = (Offset.adel g)⁻¹ • d) : G.FiniteClasses := by
  obtain ⟨C,hC,dense⟩ := dense_offsets n F
  intro K hK
  let O (d) := G.view d '' (univ ×ˢ ((K : Set J) ×ˢ univ))
  have op d : IsOpen (O d) := ok.openMap d _ (isOpen_univ.prod (hK.isOpen.prod isOpen_univ))
  have self d : d ∈ O d := ⟨1,⟨trivial,K.one_mem,trivial⟩,ok.view_one _⟩
  obtain ⟨p,-,cov⟩ := hC.elim_nhds_subcover O (fun d _ => (op d).mem_nhds (self d))
  refine ⟨p,fun d => ?_⟩
  obtain ⟨x,hx,g,f,⟨_,hf,_⟩,e⟩ := dense (O d) (op d) ⟨d,self d⟩
  obtain ⟨y,hy,f',⟨_,hf',_⟩,rfl⟩ := mem_iUnion₂.mp (cov hx)
  rw [← h,← ok.as_shift,ok.act] at e
  let z := f' * (g,1,1) * f⁻¹
  refine ⟨y,hy,z.1,z.2.1,K.mul_mem (K.mul_mem hf' K.one_mem) (K.inv_mem hf),z.2.2,?_⟩
  change G.view y (_ * _ * f⁻¹) = d
  rw [← ok.act,← e,ok.act,mul_inv_cancel,ok.view_one]

end OAI.NumberTheory.Langlands.Plaque
