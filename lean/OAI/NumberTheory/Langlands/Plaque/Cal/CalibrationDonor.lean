module

public import OAI.NumberTheory.Langlands.CalibrationLevel
public import OAI.NumberTheory.Langlands.Plaque.Cal.CalibrationFrame
import OAI.NumberTheory.Langlands.MGL.Maps
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Algebra.Group.OpenMapping

/-!
# Frame with a donor subgroup

Take a donor parameter group in the finite factors, containing the
level subgroup and giving it measure one. Then the frame (offset and
donor parameters) is open after thickening; and its scale compares with
the offset calibration by testing on rectangles. This also handles the
case of the level group itself as donor.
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

variable {B : Type} [Group B] [TopologicalSpace B]
  {i : B →* MGL n (Adele F)} {b : Subgroup (MGL n (Adele F))}

structure Donor (b : Subgroup (MGL n (Adele F))) (i : B →* G) : Prop where
  level : LevelOK b
  inj : Function.Injective i
  continuous : Continuous i
  arch_one (x) : MGL.arch (i x) = 1
  contains : b ≤ i.range

namespace Donor

variable (h : Donor b i)

def frame (h : Donor b i) : Offset n F × B →* G where
  toFun z := Offset.adel z.1 * i z.2
  map_one' := by simp
  map_mul' z w := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul, mul_assoc]
    have c : Commute (Offset.adel w.1) (i z.2) :=
      commute_ofArch _ (mem_finGL_iff_arch.mpr (h.arch_one z.2))
    rw [c.left_comm]

private lemma finite_split (t : T) : MGL.finite (split n F t) = 1 := by
  refine Subtype.ext (ext_eval ?_)
  intro v
  rw [Subgroup.coe_one,map_one]
  cases v with
  | finite v => exact (eval_finite _ v).trans (eval_split_finite v t)
  | infinite v => exact mem_finGL.mp (MGL.finite _).property v

lemma frame_continuous : Continuous h.frame :=
  (Offset.continuous_adel.comp continuous_fst).mul (h.continuous.comp continuous_snd)

include h in
private lemma finite_i (x : B) : (MGL.finite (i x)).val = i x := by
  rw [finite_val,h.arch_one,map_one,inv_one,one_mul]

include h in
private lemma unit_open :
    IsOpen (i ⁻¹' (b : Set G)) := by
  have m := (h.level.isOpen).preimage (continuous_finite.comp h.continuous)
  have e : (MGL.finite ∘ i) ⁻¹' (b.comap (FinGL n F).subtype : Set (FinGL n F)) =
      i ⁻¹' (b : Set G) := Set.ext fun x => by
    change (MGL.finite (i x)).val ∈ b ↔ i x ∈ b
    rw [h.finite_i]
  rwa [e] at m

variable [NeZero n]

private lemma thick_inj : Function.Injective (thick h.frame) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨⟨u,x⟩,t⟩ e
  change Offset.adel u * i x * split n F t = 1 at e
  have q := congrArg MGL.finite e
  have ufin : MGL.finite (Offset.adel u) = 1 := finite_ofArch _
  rw [map_mul,map_mul,map_one,ufin,one_mul,finite_split,mul_one] at q
  have x1 : x = 1 := h.inj (by rw [map_one,← h.finite_i,q]; rfl)
  rw [x1,map_one,mul_one] at e
  have t1 := congrArg logDet e
  rw [map_mul,degree_offset,one_mul,logDet_split,map_one] at t1
  rw [t1,map_one,mul_one] at e
  have u1 : u = 1 := Subtype.ext (by rw [← arch_adel,e,map_one]; rfl)
  rw [u1,x1,t1]
  rfl

omit [NeZero n] in
private lemma range_open : IsOpen ((thick h.frame).range : Set G) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [(h.level.isOpen |>.preimage continuous_finite).mem_nhds
    (show (1 : G) ∈ _ from by rw [mem_preimage,map_one]; exact Subgroup.one_mem _)]
    with g hg
  change (MGL.finite g).val ∈ b at hg
  obtain ⟨x,hx⟩ := h.contains hg
  have ce := ofArch_mul_finite (centered g)
  have fc : MGL.finite (centered g) = MGL.finite g := by
    rw [centered_apply,map_mul,finite_split,one_mul]
  rw [fc] at ce
  have deg : logDet (ofArch (arch (centered g))) = 1 := by
    have j := congrArg logDet ce
    rwa [map_mul,degree_level h.level hg,mul_one,logDet_centered] at j
  refine ⟨((⟨arch (centered g),deg⟩,x),logDet g), ?_⟩
  change ofArch (arch (centered g)) * i x * split n F (logDet g) = _
  rw [hx,ce,← (split_commute ..).eq,split_mul_centered]

omit [NeZero n] in
private lemma image_tube (d : AutoSpace n F) (U : Set (Offset n F)) :
    orbit h.frame d '' (U ×ˢ (i ⁻¹' (b : Set G))) =
      Offset.tube d '' (U ×ˢ b) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨u,x⟩,⟨hu,hx⟩,rfl⟩
    exact ⟨(u,i x),⟨hu,hx⟩,rfl⟩
  · rintro _ ⟨⟨u,y⟩,⟨hu,hy⟩,rfl⟩
    change y ∈ b at hy
    obtain ⟨x,rfl⟩ := h.contains hy
    exact ⟨(u,x),⟨hu,hy⟩,rfl⟩

omit [NeZero n] in
private lemma tube_inj {d : AutoSpace n F} {U : Set (Offset n F)}
    (inj : InjOn (Offset.tube d) (U ×ˢ b)) :
    InjOn (orbit h.frame d) (U ×ˢ (i ⁻¹' (b : Set G))) := by
  rintro ⟨u,x⟩ ⟨hu,hx⟩ ⟨v,y⟩ ⟨hv,hy⟩ eq
  have p : (u,i x) = (v,i y) := @inj (u,i x) ⟨hu,hx⟩ (v,i y) ⟨hv,hy⟩ eq
  rw [Prod.mk.injEq] at p ⊢
  exact ⟨p.1,h.inj p.2⟩

lemma chart (d : AutoSpace n F) : ∃ V ∈ 𝓝 1, InjOn (orbit h.frame d) V := by
  obtain ⟨U,hu,q⟩ := tube_small b h.level d
  exact ⟨_, prod_mem_nhds hu (h.unit_open.mem_nhds
    (by rw [mem_preimage,map_one]; exact Subgroup.one_mem _)), h.tube_inj q⟩

variable [IsTopologicalGroup B] [LocallyCompactSpace B] [SecondCountableTopology B]

lemma thick_emb : IsOpenEmbedding (thick h.frame) := by
  let f := thick h.frame
  have : LocallyCompactSpace f.range := h.range_open.locallyCompactSpace
  have c : Continuous f :=
    (h.frame_continuous.comp continuous_fst).mul (continuous_split.comp continuous_snd)
  exact .of_continuous_injective_isOpenMap c h.thick_inj
    (h.range_open.isOpenMap_subtype_val.comp
      (f.rangeRestrict.isOpenMap_of_sigmaCompact f.rangeRestrict_surjective (c.subtype_mk _)))

variable [T2Space B] [MeasurableSpace B] [BorelSpace B]

include h in
lemma frame_unimod : Unimodular (Offset n F × B) :=
  thick_unimod h.thick_emb

variable [HasFiniteVolume]
  (m : Measure B) [m.IsHaarMeasure]
  (norm : m (i ⁻¹' (b : Set (MGL n (Adele F)))) = 1)
include h norm

private lemma law (ν : Measure (Offset n F)) [ν.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ Offset.Calibrated b (c • ν) ∧
      ∀ (d : AutoSpace n F) V, MeasurableSet V → InjOn (orbit h.frame d) V →
        markMeasure n F (orbit h.frame d '' V) = c * ν.prod m V := by
  have := Measure.prod.instIsHaarMeasure ν m
  obtain ⟨c,p,q,H⟩ := scale h.thick_emb (ν.prod m)
  refine ⟨c,p,q,fun d U mU inj => ?_,H⟩
  rw [← h.image_tube, H _ _ (mU.prod h.unit_open.measurableSet) (h.tube_inj inj),
    prod_prod,norm,mul_one, Measure.smul_apply, smul_eq_mul]

lemma calibrated : Offset.Calibrated b (Offset.Haar n F b) := by
  apply Offset.calibrated_haar_of_exists
  obtain ⟨c,p,q,cal,_⟩ := law h m norm Measure.haar
  exact ⟨_, IsHaarMeasure.smul _ p q,cal⟩

lemma calibration (d : AutoSpace n F) {V} (mV : MeasurableSet V)
    (inj : InjOn (orbit h.frame d) V) :
    markMeasure n F (orbit h.frame d '' V) = (Offset.Haar n F b).prod m V := by
  let ν := Offset.Haar n F b
  obtain ⟨c,_,_,cal,H⟩ := law h m norm ν
  obtain ⟨U,hu,j⟩ := tube_small b h.level d
  obtain ⟨K,k,hk,sub⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hu)
  rw [mem_interior_iff_mem_nhds] at hk
  have inj' : InjOn (Offset.tube d) (K ×ˢ b) :=
    j.mono (prod_mono (sub.trans interior_subset) Subset.rfl)
  have e : (c • ν) K = ν K :=
    (cal d K k.measurableSet inj').symm.trans
      (calibrated h m norm d K k.measurableSet inj')
  have c1 : c = 1 :=
    (ENNReal.mul_left_inj (ν.measure_pos_of_mem_nhds hk).ne' k.measure_ne_top).mp
      (by rw [one_mul]; exact e)
  rw [H d V mV inj,c1,one_mul]

end Donor

variable (n F)

private lemma basic (hb : LevelOK b) :
    Donor b b.subtype where
  level := hb
  inj := Subtype.val_injective
  continuous := continuous_subtype_val
  arch_one x := level_arch hb x.property
  contains _ hx := ⟨⟨_,hx⟩,rfl⟩

local instance level_countable : SecondCountableTopology b :=
  (show IsInducing (fun x : b => x.val) from ⟨rfl⟩).secondCountableTopology

variable [NeZero n]

set_option synthInstance.maxSize 1024 in
lemma offset_right (b : Subgroup (MGL n (Adele F))) : (Offset.Haar n F b).IsMulRightInvariant := by
  have : Unimodular (Offset n F) := by
    have := (basic n F (levelOK_levelK one_ne_zero)).frame_unimod
    constructor
    intro x
    have e := Unimodular.mod_eq_one (x,(1 : levelK n F 1))
    rwa [modularCharacter_prod,map_one,mul_one] at e
  exact Unimodular.right _

lemma offset_calibrated [HasFiniteVolume] (b : Subgroup (MGL n (Adele F))) (hb : LevelOK b) :
    Offset.Calibrated b (Offset.Haar n F b) := by
  have := isCompact_iff_compactSpace.mp hb.compact
  apply (basic n F hb).calibrated (haarProb _)
  rw [show b.subtype ⁻¹' (b : Set G) = univ
    from eq_univ_of_forall (fun x => x.property), measure_univ]

end OAI.NumberTheory.Langlands.Plaque.Cal
