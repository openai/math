module

public import OAI.NumberTheory.Langlands.Profile.Margin
public import OAI.NumberTheory.Langlands.Profile.Thin
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# Margin paying for the thickness, uniformly in quotient-lifts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter

open scoped Topology
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [CompactSpace G] [T2Space G]

/-- The profile b fits between sentry E and layer f, even wobbling
the address within a Lie fiber. -/
def Reaches (q : LieQuotient G) (b E f : Profile G) : Prop :=
  ∀ a z y, TimeGroup.map q.proj y = TimeGroup.map q.proj z →
    0 < f a → 0 < b z → f a + b z / scale a ≤ E (a * y)

theorem reaches_of_margin {b E : Profile G} (h : b.Margin E) :
    ∃ q, ∀ᶠ f in Profile.thin G, Reaches q b E f := by
  obtain ⟨δ,hδ,hU⟩ := h.uniform_left
  obtain ⟨C,hC⟩ := b.bdd
  have hV : ∀ᶠ a : TimeGroup G in 𝓝 1, C * |(scale a)⁻¹ - 1| < δ/2 :=
    (continuous_const.mul (((continuous_scale.inv₀ (fun _ => (scale_pos _).ne')).sub
      continuous_const).abs)).continuousAt.eventually_lt continuousAt_const
        (by simpa using half_pos hδ)
  have ht : Tendsto (fun p : TimeGroup G × G => p.1 * (1,p.2))
      (𝓝 (1,1)) (𝓝 1) := by
    have : Continuous fun p : TimeGroup G × G => p.1 * (1,p.2) := by fun_prop
    simpa using! this.tendsto (1,1)
  have hz := ((continuous_fst.tendsto (1,1)).eventually hV).and (ht.eventually hU)
  rw [nhds_prod_eq] at hz
  obtain ⟨u,hu,v,hv,huv⟩ := mem_prod_iff.mp hz
  obtain ⟨q,hq⟩ := LieQuotient.exists_kernel_subset hv
  refine ⟨q,?_⟩
  filter_upwards [Profile.eventually_thin_mem hu (half_pos hδ)] with f hf
  obtain ⟨hfu,hfδ⟩ := Profile.thin_one.mp hf
  intro a z y he ha hb
  let k := (y*z⁻¹).2
  have hk : TimeGroup.map q.proj (y*z⁻¹) = 1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
  have hkv : k ∈ v := by
    apply hq
    rw [← q.ker_proj]
    exact congrArg Prod.snd hk
  obtain ⟨hs,hw⟩ := huv (a := (a,k)) ⟨hfu ha.ne',hkv⟩
  have hy : a * (1,k) * z = a * y := by
    rw [show (1,k) = y*z⁻¹ from Prod.ext (congrArg Prod.fst hk).symm rfl,
      mul_assoc,mul_assoc,inv_mul_cancel,mul_one]
  rw [← hy]
  refine le_trans ?_ (hw z (subset_tsupport _ hb.ne')).le
  have hsmall : b z * ((scale a)⁻¹ - 1) < δ/2 :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hb.le).trans_lt
      ((mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC z)) (abs_nonneg _)).trans_lt hs)
  rw [div_eq_mul_inv]
  linarith [hfδ a]

end OAI.NumberTheory.Langlands.FundamentalCurve
