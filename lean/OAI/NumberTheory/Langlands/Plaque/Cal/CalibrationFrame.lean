module

public import OAI.NumberTheory.Langlands.Offset
public import OAI.NumberTheory.Langlands.MGL.QuotBasic
public import OAI.NumberTheory.Langlands.ModularCharacter
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Calibration in adelic frames

Consider a group of view changes (a frame) such that these parameters
together with the split parameter map openly and injectively to adelic GL.
The fiber integration formula on the automorphic quotient gives an exact
volume law in injective charts, on testing with an indicator times a unit
interval in the split coordinate.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal Pointwise

namespace OAI.NumberTheory.Langlands.Plaque.Cal

open MeasureTheory.Langlands

open MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "T" => Multiplicative ℝ


section Mark

variable [NeZero n]

lemma mark_prob [HasFiniteVolume] : IsProbabilityMeasure (markMeasure n F) :=
  ⟨by rw [markMeasure,Measure.smul_apply,smul_eq_mul,
    ENNReal.inv_mul_cancel (measure_univ_pos.mpr (NeZero.ne _)).ne'
      (measure_ne_top _ _)]⟩

lemma mark_invariant (g : G) : MeasurePreserving (g • ·) (markMeasure n F) (markMeasure n F) := by
  unfold markMeasure
  exact measurePreserving_smul ..

end Mark

section Thick

variable {S : Type} [Group S] (f : S →* MGL n (Adele F))

def orbit (d : AutoSpace n F) (s : S) : AutoSpace n F :=
  (f s)⁻¹ • d

lemma proj_orbit (g : G) (s : S) : toAuto (g * f s) = orbit f (toAuto g) s :=
  toAuto_mul ..

/-- Frame with the split parameter put back in. -/
def thick : S × T →* G where
  toFun z := f z.1 * split n F z.2
  map_one' := by simp
  map_mul' z w := by
    rw [Prod.fst_mul, Prod.snd_mul, map_mul,map_mul,mul_assoc, mul_assoc]
    rw [(split_commute z.2 (f w.1)).left_comm]

lemma thick_apply (s : S) (t : T) :
    thick f (s,t) = f s * split n F t := rfl

lemma proj_thick (g : G) (s : S) (t : T) :
    toAuto (g * thick f (s,t)) = orbit f (toAuto g) s := by
  rw [thick_apply,← mul_assoc,← (split_commute t _).eq,toAuto_split_mul, proj_orbit]

variable {f}

/-- Description of a fiber of a thickened image when the orbit map is injective. -/
private lemma fiber (g : G) {U : Set S} (inj : InjOn (orbit f (toAuto g)) U)
    (I : Set T) (rigid : Function.Injective (ratSplit n F))
    (x : G) (hx : toAuto x ∈ orbit f (toAuto g) '' U) :
    ∃ γ, ∃ a : T,
      (fun p => ratSplit n F p * x) ⁻¹' (g • (thick f '' (U ×ˢ I))) =
        {γ} ×ˢ (a • I) := by
  obtain ⟨s,hs,h⟩ := hx
  obtain ⟨γ,a,e⟩ := toAuto_eq.mp ((proj_orbit f g s).trans h)
  have e' (t) : ratSplit n F (γ,a*t) * x = g * thick f (s,t) := by
    rw [ratSplit_apply,map_mul,thick_apply,← mul_assoc g,← e,mul_assoc _ x,
      ← (split_commute t x).eq]
    simp only [mul_assoc]
  refine ⟨γ,a,?_⟩
  ext p
  constructor
  · rintro ⟨_, ⟨⟨s',t⟩,⟨hs',ht⟩,rfl⟩, hp⟩
    change g * thick f (s',t) = ratSplit n F p * x at hp
    have proj : orbit f (toAuto g) s' = toAuto x := by
      rw [← proj_thick _ _ _ t,hp,ratSplit_apply,mul_assoc,toAuto_rat_mul,toAuto_split_mul]
    have eq : s' = s := inj hs' hs (proj.trans h.symm)
    rw [eq,← e'] at hp
    rw [← rigid (mul_right_cancel hp)]
    exact ⟨rfl,smul_mem_smul_set ht⟩
  · rcases p with ⟨δ,r⟩
    rintro ⟨hδ, ⟨t,ht,rfl⟩⟩
    change δ = γ at hδ
    subst δ
    exact ⟨_,mem_image_of_mem _ (show (s,t) ∈ U ×ˢ I from ⟨hs,ht⟩),(e' t).symm⟩

variable [TopologicalSpace S] (hf : IsOpenEmbedding (thick f))
include hf

lemma orbit_open (d : AutoSpace n F) : IsOpenMap (orbit f d) := by
  obtain ⟨g,rfl⟩ := toAuto_surjective d
  intro U o
  have eq :
      orbit f (toAuto g) '' U = toAuto '' (g • (thick f '' (U ×ˢ univ))) := by
    apply Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩
      exact ⟨_,smul_mem_smul_set ⟨(s,1),⟨hs,trivial⟩,rfl⟩,proj_thick ..⟩
    · rintro _ ⟨_,⟨_, ⟨⟨s,t⟩,⟨hs,_⟩,rfl⟩, rfl⟩,rfl⟩
      exact ⟨s,hs,(proj_thick ..).symm⟩
  rw [eq]
  exact isOpenQuotientMap_toAuto.isOpenMap _
    ((hf.isOpenMap _ (o.prod isOpen_univ)).smul _)

lemma orbit_continuous (d : AutoSpace n F) : Continuous (orbit f d) := by
  obtain ⟨g,rfl⟩ := toAuto_surjective d
  have eq : orbit f (toAuto g) = fun s => toAuto (g * thick f (s,1)) :=
    funext fun s => (proj_thick ..).symm
  rw [eq]
  exact continuous_toAuto.comp (continuous_const.mul
    (hf.continuous.comp (continuous_id.prodMk continuous_const)))

variable [NeZero n] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S]

private lemma slice_law {I : Set T} (mI : MeasurableSet I) (one : volume I = 1)
    (d : AutoSpace n F) {U : Set S} (mU : MeasurableSet U)
    (inj : InjOn (orbit f d) U) :
    spaceMeasure n F (orbit f d '' U) = adelHaar n F (thick f '' (U ×ˢ I)) := by
  obtain ⟨g,rfl⟩ := toAuto_surjective d
  let := polishSpace_of_lc S
  have mO := mU.image_of_continuousOn_injOn (orbit_continuous hf _).continuousOn inj
  let B := g • (thick f '' (U ×ˢ I))
  have mB : MeasurableSet B :=
    (Homeomorph.mulLeft g).isOpenEmbedding.measurableEmbedding.measurableSet_image'
      (hf.measurableEmbedding.measurableSet_image' (mU.prod mI))
  apply withRatDiscrete n F
  intro _ _ _ _ _
  rw [← measure_smul (adelHaar n F) g]
  change _ = adelHaar n F B
  rw [← lintegral_indicator_one mB, isQHaar_auto.lintegral (measurable_one.indicator mB),
    spaceMeasure, map_apply measurable_toAuto mO,
    ← lintegral_indicator_one (measurable_toAuto mO)]
  refine lintegral_congr fun x => ?_
  let F₀ := fun p => ratSplit n F p * x
  have m : MeasurableSet (F₀ ⁻¹' B) :=
    (ratSplit_closedEmbedding.continuous.measurable.mul_const x) mB
  have eq (p) : B.indicator (1 : G → ℝ≥0∞) (ratSplit n F p * x) =
      (F₀ ⁻¹' B).indicator 1 p := rfl
  simp_rw [eq]
  rw [lintegral_indicator_one m]
  by_cases hx : x ∈ toAuto ⁻¹' (orbit f (toAuto g) '' U)
  · obtain ⟨γ,a,E⟩ := fiber g inj I ratSplit_closedEmbedding.injective x hx
    change F₀ ⁻¹' B = _ at E
    rw [indicator_of_mem hx,E,prod_prod, measure_smul,one,count_singleton,one_mul]
    rfl
  · have e : F₀ ⁻¹' B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro p ⟨_, ⟨⟨s,t⟩,⟨hs,_⟩,rfl⟩, hp⟩
      change g * thick f (s,t) = ratSplit n F p * x at hp
      refine hx ⟨s,hs,?_⟩
      rw [← proj_thick _ _ _ t,hp,ratSplit_apply,mul_assoc,toAuto_rat_mul,toAuto_split_mul]
    rw [indicator_of_notMem hx,e,measure_empty]

variable [IsTopologicalGroup S]

omit [NeZero n] in
lemma thick_unimod : Unimodular S := by
  have := IsHaarMeasure.comap (mH := inferInstance) (adelHaar n F) hf
  have : (adelHaar n F).Regular := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have := Unimodular.right (adelHaar n F)
  have := IsMulRightInvariant.comap (adelHaar n F) hf.measurableEmbedding
  have := unimodular_of_right ((adelHaar n F).comap (thick f))
  refine ⟨fun s => ?_⟩
  have h := Unimodular.mod_eq_one (s,(1:T))
  rwa [modularCharacter_prod,map_one,mul_one] at h

lemma scale [HasFiniteVolume] (m : Measure S) [m.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      ∀ (d : AutoSpace n F) (U : Set S), MeasurableSet U → InjOn (orbit f d) U →
        markMeasure n F (orbit f d '' U) = c * m U := by
  let I : Set T := (Icc 0 1 : Set ℝ)
  have mI : MeasurableSet I := (measurableSet_Icc (α := ℝ))
  have one : volume I = 1 := by
    change volume (Icc 0 1 : Set ℝ) = 1
    rw [Real.volume_Icc]; simp
  let m₀ := (adelHaar n F).comap (thick f)
  have : m₀.IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) _ hf
  let w := spaceMeasure n F univ
  have hw : w ≠ 0 := (measure_univ_pos.mpr (NeZero.ne _)).ne'
  have fw : w ≠ ⊤ := measure_ne_top _ _
  let c := haarScalarFactor m₀ (m.prod volume)
  have cp : 0 < c := haarScalarFactor_pos_of_isHaarMeasure ..
  refine ⟨w⁻¹ * c, mul_ne_zero (by simpa) (by exact_mod_cast cp.ne'),
    ENNReal.mul_ne_top (by simpa) ENNReal.coe_ne_top, fun d U mU inj => ?_⟩
  have eq : m₀ = c • m.prod volume := isMulLeftInvariant_eq_smul ..
  rw [markMeasure,Measure.smul_apply, slice_law hf mI one d mU inj,
    ← hf.measurableEmbedding.comap_apply]
  change w⁻¹ * m₀ (U ×ˢ I) = _
  rw [eq,Measure.smul_apply,prod_prod,one,mul_one,mul_assoc]
  rfl

end Thick
end OAI.NumberTheory.Langlands.Plaque.Cal
