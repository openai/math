module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loss
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Bump
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Valid
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Nib
import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.BasicEnergy
import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# The drain filter is proper
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} {T : Tower B}

open Filter Topology TimeGroup
open scoped NNReal ENNReal

private theorem stage_nhds {U : Set T.Z} (hU : U ∈ 𝓝 1) :
    ∃ (q : LieQuotient T.K) (V : Set (TimeGroup q.G)),
      V ∈ 𝓝 1 ∧ TimeGroup.map q.proj ⁻¹' V ⊆ U := by
  rw [nhds_prod_eq] at hU
  obtain ⟨u,hu,v,hv,h⟩ := mem_prod_iff.mp hU
  obtain ⟨q,D,o,d,s⟩ := LieQuotient.basis hv
  have hD : D ∈ 𝓝 1 := o.mem_nhds (by simpa using d)
  refine ⟨q,u ×ˢ D,?_,fun z hz => h ⟨hz.1,s hz.2⟩⟩
  rw [nhds_prod_eq]
  exact prod_mem_prod hu hD

private theorem tiny_coeff (C m E d : ℝ) (hm : 0 < m) (hd : 0 < d) :
    ∃ a : ℝ≥0, 0 < (a : ℝ) ∧ (a : ℝ) * C ≤ d ∧
      (a : ℝ) * m < 1 ∧ (a : ℝ)^2 * E ≤ d * ((a : ℝ) * m) := by
  have h (b : ℝ) {t : ℝ} (ht : 0 < t) :
      ∀ᶠ a : ℝ in 𝓝[>] 0, a * b < t :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const b))
      (gt_mem_nhds (by simpa using ht))
  obtain ⟨a, ha, hC, ha', he⟩ := (eventually_mem_nhdsWithin.and
    ((h C hd).and ((h m zero_lt_one).and (h E (mul_pos hd hm))))).exists
  change 0 < a at ha
  refine ⟨⟨a,ha.le⟩,ha,hC.le,ha',?_⟩
  change a^2 * E ≤ d * (a * m)
  nlinarith [mul_le_mul_of_nonneg_left he.le ha.le]

variable (A : T.Atlas) [A.Valid] [A.Unit] [LengthComplete B.R.G]

private theorem cheap (c : Backdrop T) [c.Valid] (f : Profile c.sky.G)
    (hm : f.mass < 1) {d : ℝ} (hd : (c.sky.energy f : EReal) ≤ ↑(d * f.mass)) :
    A.label.source.height 1 (inflate c.q f) ≤
      ENNReal.ofReal (1 * (inflate c.q f).moment + d * (inflate c.q f).mass) := by
  have h := c.seat_height A f hm
  rw [kernel_puff] at h
  have e : -(A.label.source.T 1).d (A.label.source.ker 1 (inflate c.q f)) ≤
      ↑(1 * f.moment + d * f.mass : ℝ) := by
    refine h.le.trans ((add_le_add_left hd _).trans ?_)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [mul_nonneg f.mass_nonneg f.moment_nonneg]
  have m : A.label.source.mult = 1 := Tower.Atlas.Unit.mult
  rw [KernelSource.height, ite_eq_left zero_le_one, m, ENNReal.ofReal_one, div_one,
    moment_inflate, mass_inflate]
  exact EReal.toENNReal_le_toENNReal e

variable [B.Valid] [T.Valid] [HaveLevelWave] [WaveTheory.{0}]

private theorem focused (c : Backdrop T) [c.Valid]
    {U : Set T.Z} {V : Set c.sky.Z} (hV : V ∈ 𝓝 1)
    (hU : TimeGroup.map c.q.proj ⁻¹' V ⊆ U) {d : ℝ} (hd : 0 < d) :
    ∃ f, A.label.source.Focus 1 U d f ∧ Continuous f ∧ Native c.q f := by
  obtain ⟨f,cf,s,hm,e⟩ := c.exists_profile hV
  obtain ⟨C,b⟩ := f.isSignal.bdd
  obtain ⟨a,pa,l,ha,he⟩ := tiny_coeff C _ (c.sky.energy f).toReal _ hm hd
  let g := inflate c.q (a • f)
  have cg : Continuous g := by
    have c' : Continuous (a • f) := continuous_const.mul cf
    exact c'.comp (TimeGroup.map c.q.proj).continuous
  refine ⟨g, ⟨?_,cg.lowerSemicontinuous,?_,?_,?_⟩,cg,native ..⟩
  · rw [mass_inflate, Profile.mass_smul]
    exact mul_pos pa hm
  · intro z hz
    have ne : (a : ℝ) * f (TimeGroup.map c.q.proj z) ≠ 0 := hz
    exact hU (s (right_ne_zero_of_mul ne))
  · intro z
    exact (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (b (TimeGroup.map c.q.proj z))) pa.le).trans l
  · apply cheap A c (a • f) (by rwa [Profile.mass_smul])
    rw [c.basicEnergy.smul, Profile.mass_smul]
    rw [← EReal.coe_ennreal_toReal, EReal.coe_le_coe_iff,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
    · exact he
    · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) e

theorem drain_neBot (full : ∀ q, ∃ c : Backdrop T, c.q = q ∧ c.Valid) :
    (drain A).NeBot := by
  apply inf_principal_neBot_iff.mpr
  rintro _ ⟨U,hU,d,hd,g⟩
  obtain ⟨q,V,hV,p⟩ := stage_nhds hU
  obtain ⟨c,rfl,_⟩ := full q
  obtain ⟨f,hf,cf,n⟩ := focused A c hV p hd
  exact ⟨f,g f hf,cf,c.q,n⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
