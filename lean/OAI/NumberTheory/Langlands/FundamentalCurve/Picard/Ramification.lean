module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Glue
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.LField.Closure
import OAI.NumberTheory.Langlands.ProductFormula

import OAI.NumberTheory.Langlands.GField.Globalize
import OAI.NumberTheory.Langlands.LFieldGroup
import OAI.NumberTheory.Langlands.PlacesLocal
import OAI.NumberTheory.Langlands.HeckeUnitary
import Mathlib.Topology.Algebra.ClopenNhdofOne
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.MotionArc.ArcProperties
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence

/-!
# Removing ramification

On a Galois field, if all characters unramified at finite places can be
realized (on all Galois fields), then any character unramified at almost
all finite places can be realized at almost all places simultaneously.
We globalize local extensions killing the ramification with an arbitrary
finite list of splitting requirements, on other residue characteristics,
keeping the field Galois over ℚ. Then glue over finite lists.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard
open Set _root_.Filter

variable {F : Type} [Field F] [NumberField F]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable {ι : ClosureHom ℚ F}

private noncomputable abbrev g (ι : ClosureHom ℚ F) : ZF K ι →ₜ* AbsGal ℚ :=
  ι.galMap.comp (ZF.gal K ι)

private lemma ch {B : Type} [Field B] (f f' : ClosureHom ℚ B)
    {H : OpenSubgroup (AbsGal ℚ)} (h : H.toSubgroup.Normal) (σ) :
    f.galMap σ ∈ H ↔ f'.galMap σ ∈ H := by
  suffices ∀ a b : ClosureHom ℚ B, a.galMap σ ∈ H → b.galMap σ ∈ H from
    ⟨this _ _, this _ _⟩
  intro a b ha
  obtain ⟨τ,rfl⟩ := a.exists_auto b (Subsingleton.elim ..)
  rw [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply]
  exact h.conj_mem' _ ha _

private lemma prescribe (ι : ClosureHom ℚ F)
    {s : Set Nat.Primes} (hs : s.Finite)
    (U : Nat.Primes → OpenSubgroup (AbsGal ℚ)) (hU : ∀ p, (U p).toSubgroup.Normal) :
    ∃ E : GField, ∀ (v : FinPlace F), v.p ∈ s → ∀ (Q : Prolong K ι v) (z : Q.D),
      g ι z.val ∈ E.U ↔ g ι z.val ∈ U v.p := by
  let p (i : s) := i.val.val
  have : ∀ i, Fact (p i).Prime := fun i => ⟨i.val.property⟩
  let α i := ClosureHom.of (algebraMap ℚ ℚ_[p i])
  have := hs.fintype
  obtain ⟨E, -, h⟩ := GField.globalize p (Subtype.val_injective.comp Subtype.val_injective)
    α (fun i => (U i).comap (α i).galMap.toMonoidHom (α i).galMap.continuous)
    (fun i => (hU _).comap _)
  refine ⟨E, fun v hv Q z => ?_⟩
  let i : s := ⟨v.p,hv⟩
  let β := ClosureHom.of (algebraMap ℚ_[v.p.val] v.Comp)
  have : g ι z.val = (Q.loc.comp ι).galMap (Q.toGal z) := by
    rw [ClosureHom.comp_galMap_apply, Q.galMap_toGal]; rfl
  let f := β.comp (α i)
  rw [this, ch _ f E.normal_U, ch (Q.loc.comp ι) f (hU _)]
  unfold f
  rw [ClosureHom.comp_galMap_apply]
  exact h i _

variable [StabProjection K] (η : IdeleClass F →ₜ* Circle)

private lemma small (ι : ClosureHom ℚ F) {s : Set (FinPlace F)} (hs : s.Finite) :
    ∃ (U : OpenSubgroup (AbsGal ℚ)), U.toSubgroup.Normal ∧
      ∀ v ∈ s, ∀ (Q : Prolong K ι (v : FinPlace F)) (z : Q.D),
        Q.time z = 1 → g ι z.val ∈ U → η (Q.locClass z) = 1 := by
  let P (v : s) := Prolong.std K ι v.val
  let W (v : s) := (fun z : (P v).D => g ι z.val) ''
    ((P v).time ⁻¹' {1} ∩ {z | 1/2 ≤ ‖(η ((P v).locClass z) : ℂ) - 1‖})
  have := hs.fintype
  have hc : IsClosed (⋃ v, W v) := by
    refine isClosed_iUnion_of_finite fun v => IsCompact.isClosed ?_
    exact (((P v).time_isProperMap.isCompact_preimage isCompact_singleton).inter_right
      (isClosed_le continuous_const (by fun_prop))).image (by fun_prop)
  have h1 : 1 ∈ (⋃ v, W v)ᶜ := by
    intro h
    obtain ⟨v,z,⟨-,hb⟩,hz⟩ := mem_iUnion.mp h
    have he : (P v).toWeil z = 1 := by
      rw [(P v).toWeil_eq_iff, map_one, map_one]
      apply ι.injective_galMap ι.finite
      rwa [map_one]
    norm_num [Prolong.locClass, he] at hb
  obtain ⟨U,hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    hc.isOpen_compl h1
  refine ⟨_,U.isNormal', fun v hv Q z ht hm => ?_⟩
  let i : s := ⟨v,hv⟩
  obtain ⟨x,hx⟩ := (P i).toWeil_surjective (Q.toWeil z)
  have hxt : (P i).time x = 1 := by
    rw [← Prolong.ntime_toWeil, hx, Q.ntime_toWeil, ht]
  have hg : g ι x.val ∈ U.toOpenSubgroup := by
    have h := ch ((P i).loc.comp ι) (Q.loc.comp ι) U.isNormal'
      (LocalWeil.toGalois _ ((P i).toWeil x))
    rw [ClosureHom.comp_galMap_apply, ClosureHom.comp_galMap_apply] at h
    simpa only [Prolong.toGalois_toWeil, Prolong.galMap_toGal] using!
      h.mpr (by rw [hx,Q.toGalois_toWeil,Q.galMap_toGal]; exact hm)
  rw [show Q.locClass z = (P i).locClass x by simp [Prolong.locClass,hx]; rfl]
  apply Subtype.ext
  apply eq_one_of_small_powers
  intro n
  by_contra! hn
  apply hu (show g ι (x ^ n).val ∈ U.toOpenSubgroup by
    rw [show (x ^ n).val = x.val ^ n from rfl, map_pow]; exact pow_mem hg _)
  exact mem_iUnion.mpr ⟨i, x ^ n,
    ⟨by simp [hxt], by simpa using hn.le⟩, rfl⟩

omit [StabProjection K] in
private lemma extension [IsGalois ℚ F] (ι : ClosureHom ℚ F)
    {s : Set Nat.Primes} (hs : s.Finite)
    (U : Nat.Primes → OpenSubgroup (AbsGal ℚ)) (hU : ∀ p, (U p).toSubgroup.Normal) :
    ∃ (E : GField) (a : MotionArc K ι E.base),
      ∀ (v : FinPlace F), v.p ∈ s → ∀ (Q : Prolong K ι v) (z : Q.D),
        z.val ∈ range a.map ↔ g ι z.val ∈ U v.p := by
  obtain ⟨J,h⟩ := prescribe (K := K) ι hs U hU
  let F' := ι.openRange ι.finite
  have : F'.toSubgroup.Normal := by
    apply (ι.normal_range_iff ι.finite).mpr
    rw [Subsingleton.elim ι.base (algebraMap ℚ F)]
    exact (RingHom.isGalois_algebraMap _ _).mpr inferInstance
  let E := GField.fixed (F' ⊓ J.U)
    (inferInstanceAs (F'.toSubgroup ⊓ J.U.toSubgroup).Normal)
  have eu : E.base.range = F'.toSubgroup ⊓ J.U.toSubgroup := by
    rw [LField.range_base, GField.U_fixed]
    rfl
  obtain ⟨f,hf⟩ := ι.exists_factor ι.finite E.base (by rw [eu]; exact inf_le_left)
  refine ⟨E, MotionArc.incl K f hf, fun v hv Q z => ?_⟩
  have e (σ) : E.base.galMap σ = ι.galMap (f.galMap σ) := by
    rw [← ClosureHom.comp_galMap_apply,hf]
  have iff : g ι z.val ∈ E.base.range ↔ g ι z.val ∈ J.U := by
    rw [eu]
    exact ⟨fun h => h.2, fun h => ⟨⟨ZF.gal K ι z,rfl⟩,h⟩⟩
  rw [← h v hv, MotionArc.mem_range_map, ← iff]
  constructor
  · rintro ⟨σ,he⟩
    change f.galMap σ = _ at he
    exact ⟨σ, (e σ).trans (congrArg _ he)⟩
  · rintro ⟨σ,he⟩
    exact ⟨σ, ι.injective_galMap ι.finite ((e σ).symm.trans he)⟩

variable (K ι)

/-- Character unramified at one finite place (kills local units),
expressed using prolongations. -/
@[expose] def Unram (v : FinPlace F) : Prop :=
  ∀ (Q : Prolong K ι v) (z : Q.D), Q.time z = 1 → η (Q.locClass z) = 1

@[expose] def RealizesUnram : Prop :=
  ∀ (F : GField) (η : IdeleClass F →ₜ* Circle),
    (∀ v, Unram K F.base η v) → ∃ f : ZF K F.base →ₜ* Circle, PicardRealizes η f

lemma unram_iff [LocalReciprocity] (v : FinPlace F) :
    Unram K ι η v ↔ ∀ a : v.Compˣ, localTime _ a = 1 → η (IdeleClass.single v a) = 1 := by
  have tm (Q : Prolong K ι v) z a (e : Q.locClass z = IdeleClass.single v a) :
      localTime _ a = Q.time z := by
    rw [← IdeleClass.time_single, ← e, Q.time_locClass]
  constructor
  · intro h a ha
    let Q := Prolong.std K ι v
    obtain ⟨z,hz⟩ := Q.range_locClass.ge (mem_range_self a)
    rw [← hz]
    exact h Q z ((tm Q z a hz).symm.trans ha)
  · intro h Q z hz
    obtain ⟨a,ha⟩ := Q.range_locClass.le (mem_range_self z)
    rw [← ha]
    exact h a ((tm Q z a ha.symm).trans hz)

variable [WeilLocalization] [GlobalWeilLaws]

theorem partial_of_unram [IsGalois ℚ F] [PrimeDistribution K]
    (h : RealizesUnram K)
    (hc : ∀ᶠ v in cofinite, Unram K ι η v) :
    ∃ f : ZF K ι →ₜ* Circle,
      ∀ᶠ v : FinPlace F in cofinite,
        ∀ (Q : Prolong K ι v) (z : Q.D), f z.val = η (Q.locClass z) := by
  classical
  let s := {v | ¬ Unram K ι η v}
  have hs : s.Finite := hc
  let b := FinPlace.p '' s
  have hb : b.Finite := hs.image _
  obtain ⟨U,hU,hu⟩ := small (K := K) η ι hs
  let D (p : Nat.Primes) := if p ∈ b then U else ⊤
  have good : {v : FinPlace F | v.p ∉ b} ∈ cofinite :=
    (Tendsto.cofinite_of_finite_preimage_singleton (FinPlace.finite_over F)).eventually
      (hb.compl_mem_cofinite)
  have sp : ∀ t ⊆ {v : FinPlace F | v.p ∉ b}, t.Finite → SplitsOn K ι η t := by
    intro t ht ft
    obtain ⟨E,a,ha⟩ := extension (K := K) ι (hb.union (ft.image FinPlace.p)) D
      (fun p => by unfold D; split; exact hU; change (⊤ : Subgroup _).Normal; infer_instance)
    have unr (w) : Unram K E.base (η.comp (IdeleClass.norm a.f.base)) w := by
      intro P x ht
      obtain ⟨v,Q,c,rfl,_⟩ := LocalArc.exists_below_fin P a
      change η (IdeleClass.norm c.a.f.base _) = _
      rw [← c.locClass_map]
      have ht : Q.time (c.map x) = 1 := by
        rw [Prolong.time_apply,c.coe_map, MotionArc.map_fst]; exact ht
      by_cases hv : Unram K ι η v
      · exact hv Q _ ht
      apply hu v hv Q _ ht
      have vb : v.p ∈ b := ⟨v,hv,rfl⟩
      rw [← show D v.p = U from ite_eq_left vb, ← ha v (Or.inl vb) Q]
      exact ⟨_, (c.coe_map x).symm⟩
    obtain ⟨f,hf⟩ := h E _ unr
    refine ⟨_,_,_,_,a,f,hf, fun v hv Q z => ?_⟩
    rw [ha v (Or.inr ⟨v,hv,rfl⟩), show D v.p = ⊤ from ite_eq_right (ht hv)]
    trivial
  obtain ⟨f,hf⟩ := partial_of_split _ _ _ (mem_inf_of_left good) sp
  exact ⟨f, mem_of_superset good (fun v hv => hf v hv)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
