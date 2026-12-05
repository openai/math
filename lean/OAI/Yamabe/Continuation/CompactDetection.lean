module

public import OAI.Yamabe.Cohomology.AlexanderSpanier
public import Mathlib.Topology.Homotopy.LocallyContractible
import OAI.Yamabe.Cohomology.LocalDuality
import OAI.Yamabe.Cohomology.HomotopyInvariance
import OAI.Yamabe.Cohomology.DualComplex

namespace OAI

/-!
# Detection on compact carriers

Suppose Alexander–Spanier cohomology of a metrizable locally contractible
space vanishes in degree n. A cycle functional pushed from a compact space
annihilates every degree n cocycle; we show this is witnessed on some
larger compact subset.

Proof: apply abstract duality to the complex of functionals carried on compact
subsets (i.e. factoring through restriction there). This shows that in the
corresponding degree this complex has zero homology. Its local computation
uses compact restrictions of local contractions.
-/

noncomputable section
namespace Yamabe.Continuation.StratumInduction

open Cohomology.AlexanderSpanier TopologicalSpace Set

namespace SupportDetection
variable {X : Type*} [TopologicalSpace X] {K L : Set X} {U V : Opens X}

private abbrev E (X : Type*) [TopologicalSpace X] := Module.Dual ℚ (cochainComplex X)
private abbrev inc (K : Set X) : C(K, X) := ⟨Subtype.val, continuous_subtype_val⟩
private def Carried (ℓ : E X) (K : Set X) : Prop :=
  ∀ a : cochainComplex X, cochainComplex.pull (inc K) a = 0 → ℓ a = 0

variable {ℓ : E X}

private lemma through {Y : Type*} [TopologicalSpace Y] (f : C(Y, X))
    (h : ∀ y, f y ∈ L) (a : cochainComplex X) (ha : cochainComplex.pull (inc L) a = 0) :
    cochainComplex.pull f a = 0 := by
  let g : C(Y,L) := ⟨fun y => ⟨f y,h y⟩, f.continuous.subtype_mk _⟩
  rw [show f = (inc L).comp g from rfl, cochainComplex.pull_comp, ha, map_zero]

private lemma Carried.mono (h : Carried ℓ K) (hle : K ⊆ L) : Carried ℓ L :=
  fun a ha => h _ (through _ (fun y => hle y.prop) a ha)

private def live (U : Opens X) : Submodule ℚ (E X) where
  carrier := {ℓ | ∃ K, IsCompact K ∧ K ⊆ U ∧ Carried ℓ K}
  zero_mem' := ⟨_, isCompact_empty, empty_subset _, fun _ _ => rfl⟩
  add_mem' := by
    rintro ℓ m ⟨K,hK,hs,h⟩ ⟨L,hL,ht,g⟩
    refine ⟨_, hK.union hL, union_subset hs ht, fun a ha => ?_⟩
    rw [LinearMap.add_apply, h.mono subset_union_left a ha,
      g.mono subset_union_right a ha, zero_add]
  smul_mem' := by
    rintro c ℓ ⟨K,hK,hs,h⟩
    exact ⟨_, hK, hs, fun a ha => by rw [LinearMap.smul_apply, h a ha, smul_zero]⟩

private lemma live_mono : Monotone (live (X := X)) :=
  fun _ _ h _ ⟨K,hK,hs,g⟩ => ⟨K,hK,fun _ hx => h (hs hx),g⟩

-- To break up a functional, cut by indicator functions as zero-cochains.
private def cut (ℓ : E X) (f : X → ℚ) : E X :=
  ℓ.comp (LinearMap.mulLeft ℚ (cochainComplex.embed f))

private lemma cut_eq (h : Carried ℓ K) : cut ℓ (K.indicator 1) = ℓ := by
  ext a
  change ℓ (cochainComplex.embed _ * a) = _
  rw [← sub_eq_zero, ← map_sub]
  apply h
  have : K.indicator (1 : X → ℚ) ∘ (inc K) = 1 :=
    funext fun x => indicator_of_mem x.prop _
  rw [map_sub, map_mul, cochainComplex.pull_embed, this, map_one, one_mul, sub_self]

variable [MetrizableSpace X]

-- Cutting shrinks the carrier to a neighborhood of the cutter's support
-- in the original carrier.
private lemma cut_mem (h : Carried ℓ K) (hK : IsCompact K)
    (f : X → ℚ) (hu : K ∩ closure (Function.support f) ⊆ U) :
    cut ℓ f ∈ live U := by
  have := isCompact_iff_compactSpace.mp hK
  let b := cochainComplex.pull (inc K) (cochainComplex.embed f)
  obtain ⟨T,oT,hT,hcl⟩ := normal_exists_closure_subset (isClosed_supp b)
    (U.isOpen.preimage (inc K).continuous) (by
      intro x hx
      apply hu
      exact ⟨x.prop, (supp_embed f) ▸
        (show inc K x ∈ supp (cochainComplex.embed f) from supp_pull (inc K) (cochainComplex.embed f) hx)⟩)
  refine ⟨_, (isClosed_closure (s := T)).isCompact.image (inc K).continuous,
    image_subset_iff.mpr hcl, ?_⟩
  intro a ha
  have h0 := through (L := inc K '' closure T) ((inc K).comp (inc T))
    (fun x => ⟨x.val,subset_closure x.prop,rfl⟩) a ha
  rw [cochainComplex.pull_comp] at h0
  change ℓ (cochainComplex.embed f * a) = 0
  apply h
  rw [map_mul, ← supp_eq_empty]
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := supp_mul _ _ hx
  have : (⟨x,hT hx₁⟩ : T) ∈ supp (cochainComplex.pull (inc T) (cochainComplex.pull (inc K) a)) := by
    rw [supp_pull_of_open oT.isOpenMap_subtype_val]
    exact hx₂
  rwa [h0,supp_zero] at this

-- Subdivide cuts finitely, subordinate to an open cover of the carrier.
private lemma sup_le (s : Set (Opens X)) : live (sSup s) ≤ ⨆ U ∈ s, live U := by
  rintro ℓ ⟨K,hK,hs,h⟩
  let P (T : Set X) := ∀ f : X → ℚ, Function.support f ⊆ T →
    cut ℓ f ∈ ⨆ U ∈ s, live U
  suffices P K by rw [← cut_eq h]; exact this _ support_indicator_subset
  refine hK.induction_on ?_ ?_ ?_ ?_
  · intro f hf
    have eq : cut ℓ f = 0 := by
      have : f = 0 := Function.support_eq_empty_iff.mp (subset_empty_iff.mp hf)
      ext a
      change ℓ (cochainComplex.embed f * a) = 0
      rw [this, map_zero, zero_mul, map_zero]
    rw [eq]; exact Submodule.zero_mem _
  · exact fun _ _ he ht f hf => ht f (hf.trans he)
  · intro T S hT hS f hf
    let g := T.indicator f
    have eq : cut ℓ f = cut ℓ (f - g) + cut ℓ g := by
      ext a
      change ℓ (cochainComplex.embed f * a) = ℓ (cochainComplex.embed _ * a) + ℓ (cochainComplex.embed _ * a)
      rw [map_sub, sub_mul, map_sub, sub_add_cancel]
    rw [eq]
    refine Submodule.add_mem _ (hS _ ?_) (hT _ support_indicator_subset)
    intro x hx
    change f x - T.indicator f x ≠ 0 at hx
    by_cases hxT : x ∈ T
    · simp [hxT] at hx
    rw [indicator_of_notMem hxT, sub_zero] at hx
    exact (hf hx).resolve_left hxT
  · intro x hx
    obtain ⟨U,hU,hxU⟩ := Opens.mem_sSup.mp (hs hx)
    obtain ⟨T,hxT,ho,hcl⟩ := exists_mem_nhds_isClosed_subset (U.isOpen.mem_nhds hxU)
    refine ⟨T, mem_nhdsWithin_of_mem_nhds hxT, ?_⟩
    intro f hf
    exact (le_iSup₂ (f := fun U (_ : U ∈ s) => live U) U hU)
      (cut_mem h hK f fun _ hx => hcl (closure_minimal hf ho hx.2))

private def spread (X : Type*) [TopologicalSpace X] [MetrizableSpace X] :
    SupportCosheaf X ((cochainComplex X).dual 0) where
  subspace := live
  sSup s := le_antisymm (sup_le s) (iSup₂_le fun _ h => live_mono (le_sSup h))
  inf U V := le_antisymm (le_inf (live_mono inf_le_left) (live_mono inf_le_right)) (by
    rintro ℓ ⟨⟨K,hK,hs,h⟩,L,hL,ht,g⟩
    rw [← cut_eq g]
    apply cut_mem h hK
    rintro x ⟨hx,hx'⟩
    exact ⟨hs hx, ht (closure_minimal support_indicator_subset hL.isClosed hx')⟩)

omit [MetrizableSpace X] in
-- Enlarge the carrier by the image of a contraction homotopy.
private lemma enlarge (U : Set X) (hK : IsCompact K) (hs : K ⊆ U)
    (hn : (ContinuousMap.inclusion hs).Nullhomotopic) :
    ∃ L, IsCompact L ∧ L ⊆ U ∧ ∃ e : K ⊆ L, (ContinuousMap.inclusion e).Nullhomotopic := by
  have := isCompact_iff_compactSpace.mp hK
  obtain ⟨y,⟨H⟩⟩ := hn
  let f := (inc U).comp H.toContinuousMap
  let L := insert y.val (range f)
  have h0 (x : K) : f (0,x) = x.val := congrArg Subtype.val (H.map_zero_left x)
  have e : K ⊆ L := fun x hx => Or.inr ⟨_, h0 ⟨x,hx⟩⟩
  refine ⟨L,(isCompact_range f.continuous).insert _,
    insert_subset y.prop (range_subset_iff.mpr fun z => (H z).prop),
    e,⟨_,mem_insert _ _⟩,⟨?_⟩⟩
  exact {
    toFun := fun z => ⟨f z,Or.inr ⟨_,rfl⟩⟩
    continuous_toFun := f.continuous.subtype_mk _
    map_zero_left := fun x => Subtype.ext (h0 x)
    map_one_left := fun x => Subtype.ext (congrArg (Subtype.val : U → X) (H.map_one_left x))
  }

omit [MetrizableSpace X] in
private lemma nul : ∀ K L : Set X, ∀ e : K ⊆ L, (ContinuousMap.inclusion e).Nullhomotopic →
  ∀ a, (cochainComplex L).d a = 0 → ∃ c : ℚ,
    (cochainComplex K).cl (cochainComplex.pull (ContinuousMap.inclusion e) a) = c • (cochainComplex K).cl 1 := by
  rintro K L e ⟨y,h⟩ a ha
  rw [← H.pull_cl _ ha, H.pull_homotopic h, H.pull_const,cochainComplex.cl_one]
  exact ⟨_, rfl⟩

omit [MetrizableSpace X] in
-- A cycle killing the unit bounds (with enlarged carrier), by homotopy
-- invariance applied to the inclusion into the enlarged carrier.
private lemma fill (hK : IsCompact K) (hs : K ⊆ U)
    (hn : (ContinuousMap.inclusion hs).Nullhomotopic) (hc : Carried ℓ K)
    (hd : ∀ a, ℓ ((cochainComplex X).d a) = 0) (h1 : ℓ 1 = 0) :
    ∃ g ∈ live U, ((cochainComplex X).dual 0).d g = ℓ := by
  obtain ⟨L,hL,hs,e,hnull⟩ := enlarge U hK hs hn
  let p := (cochainComplex.pull (inc L)).toLinearMap
  suffices ℓ ∈ LinearMap.range ((p.comp (cochainComplex X).d).dualMap) by
    obtain ⟨g,hg⟩ := this
    exact ⟨g.comp p, ⟨L,hL,hs,fun a ha => by change g (cochainComplex.pull _ _) = _; rw [ha,map_zero]⟩, hg⟩
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  intro a ha
  have ha' : (cochainComplex L).d (cochainComplex.pull (inc L) a) = 0 := by rw [cochainComplex.d_pull]; exact ha
  obtain ⟨c,hc'⟩ := nul K L e hnull _ ha'
  rw [← map_smul, (cochainComplex K).cl_eq (by rw [cochainComplex.d_pull,ha',map_zero])
    (by rw [map_smul,cochainComplex.d_one,smul_zero])] at hc'
  obtain ⟨b,hb⟩ := hc'
  rw [← cochainComplex.pull_comp, show (inc L).comp (.inclusion e) = inc K from rfl] at hb
  obtain ⟨b,rfl⟩ := cochainComplex.pull_surjective (inc K) Subtype.val_injective b
  have h := hc (a - c • 1 - (cochainComplex X).d b) (by
    rw [map_sub,map_sub,map_smul,map_one,← cochainComplex.d_pull, hb, sub_self])
  simpa [h1,hd] using h

private lemma graded : (spread X).Graded where
  d := by
    rintro U ℓ ⟨K,hK,hs,h⟩
    exact ⟨K,hK,hs,fun a ha => h ((cochainComplex X).d a) (by rw [← cochainComplex.d_pull,ha,map_zero])⟩
  p := by
    rintro n U ℓ ⟨K,hK,hs,h⟩
    exact ⟨K,hK,hs,fun a ha => h ((cochainComplex X).p _ a) (by rw [← cochainComplex.p_pull,ha,map_zero])⟩

private lemma duality (hl : LocallyContractibleSpace X) :
    (spread X).Duality 0 LinearMap.id where
  graded := graded
  d _ _ _ := rfl
  p _ _ _ _ := rfl
  locality := by
    rintro U ℓ ⟨K,_,hs,h⟩ a ha
    exact h.mono hs a ha
  vanishesAbove := by
    intro U n hn ℓ _ hp _
    refine ⟨0,Submodule.zero_mem _,?_⟩
    rw [map_zero, ← hp.eq]
    refine Eq.symm (LinearMap.ext fun a => ?_)
    change (show E X from ℓ) ((cochainComplex X).p (0 - n) a) = 0
    rw [cochainComplex.p_negative _ (by omega), map_zero]
  basis := by
    intro x U hx
    obtain ⟨t,e,ht,hn⟩ := hl x U (U.isOpen.mem_nhds hx)
    let V : Opens X := ⟨interior t, isOpen_interior⟩
    have hxV : x ∈ V := mem_interior_iff_mem_nhds.mpr ht
    refine ⟨V,hxV,interior_subset.trans e,?_,?_⟩
    · let ℓ : E X := (LinearMap.proj x).comp cochainComplex.point.toLinearMap
      refine ⟨ℓ,⟨_,isCompact_singleton,singleton_subset_iff.mpr hxV,fun a ha => ?_⟩,
        LinearMap.ext fun a => ?_,LinearMap.ext fun a => ?_,?_⟩
      · have := cochainComplex.point_pull (inc {x}) a
        rw [ha,map_zero] at this
        exact congrFun this.symm ⟨x,rfl⟩
      · change cochainComplex.point ((cochainComplex X).p 0 a) x = cochainComplex.point a x
        rw [← cochainComplex.embed_point,cochainComplex.point_embed]
      · change cochainComplex.point ((cochainComplex X).d a) x = 0
        rw [cochainComplex.point_d]; rfl
      · change cochainComplex.point (1 : cochainComplex X) x ≠ 0
        simp
    · rintro n ℓ ⟨K,hK,hs,h⟩ _ hd h1
      have ht' : K ⊆ t := hs.trans interior_subset
      exact fill hK (ht'.trans e) (hn.comp_left (.inclusion ht')) h
        (fun a => LinearMap.congr_fun hd a) h1

end SupportDetection
open SupportDetection

/-- Finite (compact) detection of vanishing for a cycle functional pushed
from a compact space. -/
public theorem detect {X K : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [StronglyLocallyContractibleSpace X] [TopologicalSpace K] [CompactSpace K]
    (n : ℤ) (h : (cochainComplex X).Vanishes n) (f : C(K, X)) (ℓ : cochainComplex K →ₗ[ℚ] ℚ)
    (hd : ∀ a, ℓ ((cochainComplex K).d a) = 0) :
    ∃ L : Set X, IsCompact L ∧ ∃ hf : ∀ k, f k ∈ L,
      ∀ a : cochainComplex L, (cochainComplex L).HasDegree n a → (cochainComplex L).d a = 0 →
        ℓ (cochainComplex.pull (⟨fun k => ⟨f k, hf k⟩, f.continuous.subtype_mk _⟩ : C(K, L)) a) = 0 := by
  -- Push and project to degree -n.
  let j : E X := ℓ.comp (cochainComplex.pull f).toLinearMap
  have hk := isCompact_range f.continuous
  have hj : j ∈ (spread X).subspace ⊤ := by
    refine ⟨_, hk, subset_univ _, fun a ha => ?_⟩
    change ℓ (cochainComplex.pull f a) = 0
    rw [through f (mem_range_self ·) a ha, map_zero]
  have jd : ((cochainComplex X).dual 0).d j = 0 := LinearMap.ext fun a => by
    change ℓ (cochainComplex.pull f ((cochainComplex X).d a)) = 0
    rw [← cochainComplex.d_pull,hd]
  let v : E X := ((cochainComplex X).dual 0).p (-n) j
  have vd : ((cochainComplex X).dual 0).d v = 0 := by unfold v; rw [((cochainComplex X).dual 0).d_project (-n) j,jd,map_zero]
  have van (a) (hp : (cochainComplex X).HasDegree (0 - -n) a) (ha : (cochainComplex X).d a = 0) : v a = 0 := by
    rw [show 0 - -n = n by omega] at hp
    obtain ⟨b,rfl⟩ := ((cochainComplex X).cl_zero ha).mp (h _ (hp.cl ha))
    exact LinearMap.congr_fun vd b
  -- Duality supplies a primitive carried on a new compact set.
  obtain ⟨w,⟨S,hs,-,hw⟩,wd⟩ :=
    (duality StronglyLocallyContractibleSpace.locallyContractible).primitive
      (-n) v (graded.p _ hj) (RationalComplex.hasDegree_p ..) vd van
  let L := range f ∪ S
  have hf (k) : f k ∈ L := Or.inl (mem_range_self _)
  refine ⟨L,hk.union hs,hf,?_⟩
  intro a hp ha
  let g : C(K,L) := ⟨fun k => ⟨f k,hf k⟩, f.continuous.subtype_mk _⟩
  obtain ⟨a,rfl⟩ := cochainComplex.pull_surjective (inc L) Subtype.val_injective a
  have : v a = 0 := (LinearMap.congr_fun wd a).symm.trans
    (hw.mono subset_union_right _ (by rw [← cochainComplex.d_pull]; exact ha))
  change ℓ (cochainComplex.pull ((inc L).comp g) ((cochainComplex X).p (0 - -n) a)) = 0 at this
  rw [cochainComplex.pull_comp, ← cochainComplex.p_pull, show 0 - -n = n by omega,hp.eq] at this
  exact this

end Yamabe.Continuation.StratumInduction

end

end OAI
