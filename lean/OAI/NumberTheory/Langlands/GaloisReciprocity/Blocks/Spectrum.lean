module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Canvas.Reflect
import OAI.NumberTheory.Langlands.FRep.GlobalRes
import OAI.NumberTheory.Langlands.FRep.TateRamification
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.FRep.ScalarOp

/-! Applying the canvas argument to centered tuples. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open Filter Topology

open WeightMonodromy.Joint LAG

variable {F : Type} [Field F] [NumberField F]
variable {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
variable [PeriodRings]

open scoped EndTopology

variable {I : Type} {ι} {X : I → FRep (QpBar p) (AbsGal F)}
variable (hc : Centered (compared ι X) (weights X) none)
variable (K : Subgroup (G1 (compared ι X) none))

namespace Palette

open WeightMonodromy

omit [PeriodRings] in
lemma metriz {Y Z : Type} [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace Y]
    [Coord ℂ Y] [Affine ℂ Y] [CompatibleTopology ℂ Y]
    (i : Z → Y) (hi : Continuous i) (inj : Function.Injective i) :
    TopologicalSpace.MetrizableSpace Z := by
  obtain ⟨a, ha, e⟩ := Subalgebra.fg_def.mp (show (coord ℂ Y).FG from Affine.fg)
  have := ha.fintype
  let j (x : Z) (f : a) := f.val (i x)
  have hj : Continuous j := continuous_pi fun f =>
    (regular_iff_mem.mpr (e.le (Algebra.subset_adjoin f.property))).continuous_scalar.comp hi
  have h : Function.Injective j := by
    intro x y h
    exact inj (point_injective ℂ (point_eq_of_generators _ e _ _ (fun f hf _ =>
      congrFun h ⟨f, hf⟩)))
  exact (hj.isClosedEmbedding h).isEmbedding.metrizableSpace

lemma clear : (palette hc K).Clear (commonGood X) := by
  intro l v hv g hg
  refine block_ext (fun j => ?_)
  have hy : (compared ι X j).UnramifiedAt (v.restrict l.emb.base) := by
    rw [compared, FRep.unramifiedAt_map_iff]
    cases j with
    | none => exact ((FRep.good_tateLine_iff _).mpr hv.1).2
    | some i => exact hv.2 i
  rw [map_one]
  exact hy.galRes l.emb (w := v) rfl g hg

lemma cyclo (n : ℤ) (g : AbsGal F) :
    (palette hc K).tate n (rep _ g) = ι (cycloPow F p n g) := by
  change ((ν _ _ (rep _ g)) ^ n).val = _
  rw [Units.val_zpow_eq_zpow_val, ν_compared]
  simp only [cycloPow, cycloPowOver_apply', map_zpow₀, zpow_one]

lemma reg : Regular ℂ (palette hc K).w :=
  regular_subtype_iff.mpr (regular_lam _ _)

omit [PeriodRings] in
private lemma conjugate {B : Type} [Group B] {D : Subgroup B} {g x : D} (h : IsConj g x)
    {y : B} (e : y = g.val) : IsConj y x.val := by
  obtain ⟨a, ha⟩ := isConj_iff.mp h
  subst y
  exact isConj_iff.mpr ⟨a.val, congrArg Subtype.val ha⟩

lemma cg (v : FinPlace F) (x : K)
    (hx : Joint.Represents (weights X) v.q v.aFrob x) :
    IsConj ((palette hc K).fro v) ((palette hc K).i x) := by
  obtain ⟨g, hg, hx⟩ := hx
  refine conjugate hx ?_
  refine block_ext (fun j => ?_)
  rw [hg, Canvas.fro, map_mul]
  change (block _ j).ρ (hc.cochar _) * _ = _
  rw [hc.homogeneous_block j, rootInv_zpow, smul_mul_assoc, one_mul]
  rfl

lemma dense (hk : CompactForm K) :
    ZDense ℂ (Set.range (palette hc K).whirl) := by
  refine zDense_iff_forall_mem.mpr fun g => ?_
  obtain ⟨z, a, rfl⟩ := hc.factors g
  have hr : Regular ℂ (fun x : G1 (compared ι X) none => hc.cochar z * x.val) := by fun_prop
  refine zClosure_minimal ?_
    ((show ZClosed ℂ (zClosure ℂ (Set.range (palette hc K).whirl)) from zClosed_zClosure).preimage hr)
    (hk.zDense.mem_zClosure a)
  exact fun x hx => subset_zClosure ⟨(z, ⟨x, hx⟩), rfl⟩

omit [NumberField F] [PeriodRings] in
lemma zd (hk : CompactForm K) : ZDense ℂ (Set.range K.subtype) := by
  change ZDense ℂ (K.subtype.range : Set (G1 (compared ι X) none))
  rw [Subgroup.range_subtype]
  exact hk.zDense

include hc in
lemma simple (hk : CompactForm K) (j : Option I) :
    ((block (compared ι X) j).comp (palette hc K).i).Simple :=
  (((block_algebraic _ j).comp _ (regular_subgroup_subtype _)).simple_comp_iff (zd _ hk)).mpr
    (hc.simple_block_G1 j)

variable [Finite I] [GeoAPI] [BlockPurity]
variable (hg : ∀ i, (X i).Geometric) (hs : ∀ i, (X i).Simple)
include hg hs

lemma rich (j : Option I) :
    (palette hc K).Rich ι (block (compared ι X) j) (weights X j) := by
  have e : ((palette hc K).source ι (block (compared ι X) j)).Iso (withTate X j) := by
    refine (FRep.map_map ..).trans ?_
    rw [show ι.symm.toRingHom.comp (ι : _ →+* _) = RingHom.id _
      from RingHom.ext ι.symm_apply_apply]
    exact FRep.map_id _
  refine ⟨block_algebraic _ _, hc.homogeneous_block _, e.geometric_iff.mpr ?_,
    e.hasWeight_iff.mpr (withTate_hasWeight ι hg hs _)⟩
  cases j with
  | none => exact FRep.geometric_tateLine _
  | some i => exact hg _

lemma ready (hk : CompactForm K) : (palette hc K).Ready ι where
  w_central z g := Subtype.ext (lam_commute _ _ z g.val)
  i_ct := continuous_subtype_val.comp continuous_subtype_val
  r_dense := zDense _
  dense := dense hc K hk
  N_reg := regular_ν _ _
  N_w := hc.ν_cochar
  N_i x := ν_G1 _ _ x.val
  cyclo := cyclo hc K
  sep := by
    refine ⟨Option I, inferInstance, _, _, rich hc K hg hs, fun x hx =>
      Subtype.ext (Subtype.ext (block_ext (fun j => ?_)))⟩
    change _ = (block _ j).ρ 1
    rw [map_one]
    exact hx _

end Palette

open Palette

theorem prove_spectra [GeoAPI] [BlockPurity] [CompactGeneration]
    (norm : JointNormalization) (est : JointEstimate) : Spectra := by
  intro F _ _ p _ I _ ι X hg hs hc K hk
  obtain ⟨form, rep, -⟩ := (norm ι X hg hs).2.2.2.2.2 K hk
  have h := ready hc K hg hs form
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk.isCompact
  have : TopologicalSpace.MetrizableSpace K :=
    metriz _ continuous_subtype_val Subtype.val_injective
  refine ⟨h.profile (reg hc K) (clear hc K), simple hc K form,
    piece_iff _ (regular_subgroup_subtype _) K.subtype continuous_subtype_val (zd K form)
      (fun x => (h.component x).mp), ?_⟩
  choose! k hk' using rep
  refine h.reflect (clear hc K) (fun g => ?_) k (fun v hv => cg hc K v _ (hk' v hv))
    (fun s hs' hu => est ι X hg hs K hk s hs' hu k (fun v hv => hk' v (hu hv)))
  obtain ⟨z, a, e⟩ := hc.factors g
  exact ⟨z, a.val, a.property, e⟩
