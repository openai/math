/-
Parts adapted from Mathlib.GroupTheory.Index.
Copyright (c) 2021 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
This file was modified.
-/
module

public import OAI.NumberTheory.Transcendence.Arith.CFT.SpecNorm
import OAI.NumberTheory.Transcendence.Arith.Herbrand
import OAI.NumberTheory.Transcendence.Arith.SUnitDirichlet
import OAI.NumberTheory.Transcendence.Arith.Place.LocalGlobal
import OAI.NumberTheory.Transcendence.Arith.Adele.Ideal
import OAI.NumberTheory.Transcendence.Arith.Place.BaseField
import OAI.NumberTheory.Transcendence.Arith.Place.Unramified
import OAI.NumberTheory.Transcendence.Arith.CFT.LocalIndex

/-!
# Lower bound on cyclic norm index

For cyclic L/K and a sufficiently large finite set of primes S, the S-units
satisfy Hilbert 90. Thus the S-unit norm index is determined by the underlying
rational representation, and we evaluate it using Dirichlet's theorem. The
idele norm index inequality then reduces to the local index calculation.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open MAction Place Filter Function
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] {s : Set Nat.Primes}

private lemma abv_descend (hs : s.Finite) (hc : Idele.Clears K s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    (x : Lˣ)
    (hx : ∀ (g : Gal(L/K)) (w : FinPlace L), w.resPrime ∉ s →
      w.abv x = w.abv (g x)) :
    ∃ a : Kˣ, ∀ w : FinPlace L, w.resPrime ∉ s →
      w.abv x = w.abv (algebraMap K L a) := by
  have lift (v : FinPlace K) :
      ∃ u : (fin v).Completionˣ, v.resPrime ∉ s →
        ∀ w : FinPlace L, w.comap (algebraMap K L) = v → w.abv x = ‖u.val‖ := by
    obtain ⟨w,rfl⟩ := FinPlace.comap_surjective (algebraMap K L) v
    obtain ⟨a,ha⟩ := (w.comap (algebraMap K L)).exists_norm_eq_step_zpow
      ((w.valuation L x).log)
    refine ⟨Units.mk0 a (norm_pos_iff.mp (by rw [ha]; exact zpow_pos (FinPlace.step_pos _) _)),
      ?_⟩
    intro hw z hz
    rw [FinPlace.resPrime_comap] at hw
    obtain ⟨g,rfl⟩ := FinPlace.exists_smul hz.symm
    change _ = ‖a‖
    rw [FinPlace.abv_smul, ← hx g.symm w hw, ha, ← FinPlace.step_pow_relE rfl, he w hw, pow_one]
    exact w.abv_eq_step x.ne_zero
  choose u hu using lift
  let U (v : Place K) : v.Completionˣ := match v with
    | .inf _ => 1
    | .fin v => u v
  have hU : ∀ᶠ v in cofinite, U v ∈ v.subgroup := by
    have hf : ∀ᶠ w : Place L in cofinite, w.abv x = 1 := hasFiniteMulSupport x.ne_zero
    rw [eventually_iff_fin] at hf ⊢
    filter_upwards [eventually_iff_fin.mp (places_finite (K := K) hs).eventually_cofinite_notMem,
      FinPlace.eventually_above (algebraMap K L) hf] with v hv h
    obtain ⟨w⟩ := (inferInstance : Nonempty (FinPlace.Above (algebraMap K L) v))
    exact (mem_subgroup _ _).mpr fun _ ↦ (hu v hv _ w.property).symm.trans (h w)
  obtain ⟨y,hy,a,h⟩ := hc.factor ⟨U,hU⟩
  refine ⟨a, fun w hw ↦ ?_⟩
  let v := w.comap (algebraMap K L)
  have hv : v.resPrime ∉ s := by simpa [v] using hw
  have e₁ := (mem_subgroup (fin v) _).mp (Idele.mem_level.mp hy _ hv) (by simp)
  have e₂ : u v = y (fin v) * Idele.diag a (fin v) :=
    congrArg (fun x : Idele K ↦ x (fin v)) h
  rw [hu v hv w rfl, e₂, Units.val_mul, norm_mul, e₁, one_mul, Idele.diag_apply_val,
    Place.norm_algebraMap]
  exact FinPlace.abv_comap _ _ _

private def sun (K L : Type) [Field K] [Field L] [NumberField L]
    [Algebra K L] (s : Set Nat.Primes) :
    MAction Gal(L/K) (SUnits L s) where
  toFun g := SUnits.map g.toAlgHom.toRingHom
  map_one' := rfl
  map_mul' _ _ := rfl

omit [IsGalois K L] in
private lemma N_sun_val (x : SUnits L s) :
    ((sun K L s).N x).val = (field K L).N x.val := by
  rw [N_apply, N_apply]
  exact map_prod (SUnits L s).subtype _ _

private lemma h0_sun :
    (sun K L s).h0 = (SUnits.norm (S := s) (L := L) K).range.index := by
  let i := SUnits.map (S := s) (algebraMap K L)
  refine h0_eq _ i ?_ ?_ _ ?_
  · intro a b h
    exact Subtype.ext (Units.map_injective (algebraMap K L).injective
      (congrArg Subtype.val h))
  · apply le_antisymm
    · rintro _ ⟨a,rfl⟩ g
      exact Subtype.ext (Units.ext (g.commutes _))
    intro x hx
    have : x.val ∈ (field K L).fixed := fun g ↦ congrArg Subtype.val (hx g)
    rw [field_fixed] at this
    obtain ⟨a,ha⟩ := this
    exact ⟨⟨a,(map_mem_SUnits _ _).mp (ha.symm ▸ x.property)⟩, Subtype.ext ha⟩
  · intro x
    apply Subtype.ext
    rw [N_sun_val, field_N]
    rfl

private lemma H90_sun (hs : s.Finite) (hc : Idele.Clears K s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    [IsCyclic Gal(L/K)] {g : Gal(L/K)} (hg : ∀ a, a ∈ Subgroup.zpowers g) :
    (sun K L s).H90 g := by
  intro y (hy : (sun K L s).N y = 1)
  have : y.val ∈ (field K L).N.ker := by
    rw [MonoidHom.mem_ker, ← N_sun_val, hy]; rfl
  obtain ⟨x,hx⟩ := field_H90 K L hg this
  have e (w : FinPlace L) (hw : w.resPrime ∉ s) : w.abv x = w.abv (g x) := by
    have h := y.property w hw
    rw [← hx, D_apply, Units.val_div_eq_div_val, map_div₀,
      div_eq_one_iff_eq (w.abv.pos (Units.ne_zero _)).ne'] at h
    exact h
  have ex (a : Gal(L/K)) (w : FinPlace L) (hw : w.resPrime ∉ s) :
      w.abv x = w.abv (a x) := by
    obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
    change _ = w.abv ((g ^ n) x)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      have := e (w.comap (g ^ n : Gal(L/K)).toAlgHom.toRingHom) (by simp [hw])
      rw [FinPlace.abv_comap, FinPlace.abv_comap] at this
      exact this
  obtain ⟨a,ha⟩ := abv_descend hs hc he x ex
  let b := Units.map (algebraMap K L).toMonoidHom a
  have hb : field K L g b = b := Units.ext (g.commutes _)
  have hm : x / b ∈ SUnits L s := by
    intro w hw
    rw [Units.val_div_eq_div_val, map_div₀, div_eq_one_iff_eq (w.abv.pos b.ne_zero).ne']
    exact ha w hw
  refine ⟨⟨x / b, hm⟩, Subtype.ext ?_⟩
  change (field K L).D g (x / b) = _
  rw [map_div, hx, D_apply, hb, div_self', div_one]

private abbrev placeAction (K L : Type) [Field K] [Field L] [NumberField L]
    [Algebra K L] (s : Set Nat.Primes) :
    MulAction Gal(L/K) (places L s) where
  smul g w := ⟨g • w.val, (comap_mem_places _ _).mpr w.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)

attribute [local instance] placeAction

section

variable [Fintype (places L s)]

private def embed : (places L s → Multiplicative ℤ) →* SUnits L s × Multiplicative ℤ :=
  MonoidHom.mk' (fun x ↦
    let (a,n) := SUnits.augmented (fun w ↦ (x w).toAdd)
    (a.toMul, Multiplicative.ofAdd n)) (by
      intro x y
      simp only
      -- additive
      rw [show (fun w ↦ ((x*y) w).toAdd) =
        (fun w ↦ (x w).toAdd) + (fun w ↦ (y w).toAdd) from rfl, map_add]
      rfl)

private lemma embed_injective : Injective (embed (L := L) (s := s)) :=
  SUnits.augmented_injective (K := L) (S := s)

private lemma embed_index : (embed (L := L) (s := s)).range.index ≠ 0 := by
  have : Finite (_ ⧸ (embed (L := L) (s := s)).range) :=
    SUnits.augmented_cokernel_finite (K := L) (S := s)
  exact (Nat.card_pos (α := _ ⧸ (embed (L := L) (s := s)).range)).ne'

private lemma embed_apply (x : places L s → Multiplicative ℤ) :
    embed x = (∏ w, SUnits.family w ^ (x w).toAdd, ∏ w, x w) := by
  simp [embed, SUnits.augmented_apply]

omit [IsGalois K L] [NumberField K] in
private lemma embed_equiv (g : Gal(L/K)) (x : places L s → Multiplicative ℤ) :
    MAction.prod (sun K L s) (Z Gal(L/K)) g (embed x) =
      embed (perm _ _ _ g x) := by
  rw [embed_apply, embed_apply]
  apply Prod.ext
  · change sun K L s g (∏ w, _) = ∏ w, _
    rw [map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm g) _ _ (fun w ↦ ?_)
    rw [perm_apply, MulAction.toPerm_apply, inv_smul_smul, map_zpow]
    congr 1
    exact SUnits.family_equivariant g.toRingEquiv (comap_smul_self g w.val)
  · exact Fintype.prod_equiv (MulAction.toPerm g) _ _ (fun w ↦ by
      rw [perm_apply, MulAction.toPerm_apply, inv_smul_smul])

end

/-- The S-unit norm index formula, assuming S contains all ramification
and clears the base class group. -/
public lemma index_sunits (hs : s.Finite) (hc : Idele.Clears K s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    [IsCyclic Gal(L/K)] [Fintype (places K s)]
    (z : ∀ v : places K s, Above (algebraMap K L) v.val) :
    (SUnits.norm (S := s) (L := L) K).range.index * Module.finrank K L =
      ∏ v, (z v).val.relDeg (algebraMap K L) := by
  let := (places_finite (K := L) hs).fintype
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  let b (w : places L s) : places K s :=
    ⟨_, (comap_mem_places (algebraMap K L) _).mpr w.property⟩
  let r (v : places K s) : places L s :=
    ⟨(z v).val, (comap_mem_places (algebraMap K L) _).mp (by
      rw [(z v).property]; exact v.property)⟩
  have ho (w) : ∃ a : Gal(L/K), a • w = r (b w) := by
    obtain ⟨a,ha⟩ := Place.exists_smul (z (b w)).property.symm
    exact ⟨a,Subtype.ext ha⟩
  have hd (v) : (z v).val.relDeg (algebraMap K L) =
      Nat.card (MulAction.stabilizer Gal(L/K) (r v)) := by
    have e : MulAction.stabilizer Gal(L/K) (r v) = MulAction.stabilizer Gal(L/K) (z v).val :=
      Subgroup.ext (fun _ ↦ Subtype.ext_iff)
    rw [e, Place.card_stabilizer]
  obtain ⟨ha,hb⟩ := herbrand_perm (Multiplicative ℤ) hg b r
    (fun a w ↦ Subtype.ext (comap_smul a w.val)) (fun v ↦ Subtype.ext (z v).property)
    ho _ hd (fun _ ↦ pow_left_injective (relDeg_pos _ _).ne')
  have transfer_eq := transfer _ _ hg ha
    (H90_prod _ _ (H90_sun hs hc he hg) (H90_Z g)) embed embed_injective embed_index embed_equiv
  rw [hb, h0_prod, h0_sun, h0_Z, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank] at transfer_eq
  simpa [index_pow_Z] using transfer_eq.symm

public lemma mem_norm_id (x : Idele K) :
    x ∈ (Idele.normMap (algebraMap K L)).range ↔
    ∀ v w (h : (w : Place L).comap (algebraMap K L) = v),
      x v ∈ (Place.normMap h).range := by
  constructor
  · rintro ⟨y,rfl⟩ v w h
    rw [Idele.normMap_apply]
    refine prod_mem (fun z _ ↦ ?_)
    rw [Place.range_normMap_eq h z.property]
    exact ⟨_, rfl⟩
  intro hx
  have hv (v : Place K) : ∃ y : Idele L,
      Idele.normMap (algebraMap K L) y v = x v ∧
      (x v ∈ v.subgroup → ∀ w, y w ∈ w.subgroup) := by
    obtain ⟨z⟩ := (inferInstance : Nonempty (Above (algebraMap K L) v))
    obtain ⟨a,ha⟩ := hx _ _ z.property
    refine ⟨Idele.single z.val a, ?_, fun h w ↦ ?_⟩
    · rw [Idele.normMap_single z.property, Idele.single_same, ha]
    · obtain rfl | hw := eq_or_ne w z.val
      · rwa [Idele.single_same, ← Place.normMap_mem z.property, ha]
      rw [Idele.single_ne hw]; exact one_mem _
  choose y hy hmem using hv
  refine ⟨⟨fun w ↦ y (w.comap (algebraMap K L)) w, ?_⟩, Idele.ext (fun v ↦ ?_)⟩
  · filter_upwards [(Place.tendsto_comap (algebraMap K L)).eventually x.2] with w hw
    exact hmem _ hw _
  erw [← hy v, Idele.normMap_apply, Idele.normMap_apply]
  exact Finset.prod_congr rfl (fun z _ ↦
    congrArg (fun t ↦ normMap z.property (y t z.val)) z.property)

open Subgroup

-- As in Mathlib Subgroup.index_pi, with dependent fibers.
public lemma index_pi_dep {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Group (A i)]
    (H : ∀ i, Subgroup (A i)) :
    (Subgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  simp only [index, ← Nat.card_pi]
  apply Nat.card_congr
  refine Equiv.trans ?_ (Setoid.piQuotientEquiv _).symm
  apply Quotient.congrRight
  intro x y
  rw [QuotientGroup.leftRel_pi]

omit [IsGalois K L] in
private lemma diag_norm (x : Lˣ) :
    Idele.normMap (algebraMap K L) (Idele.diag x) =
      Idele.diag (Units.map (Algebra.norm K) x) :=
  Idele.ext (fun v ↦ prod_normMap v x)

private lemma global_index [IsCyclic Gal(L/K)] (hs : s.Finite)
    (hc : Idele.Clears K s) (hc' : Idele.Clears L s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    (z : ∀ v, Above (algebraMap K L) v)
    (U : ∀ v : Place K, Subgroup v.Completionˣ)
    (hu : (Idele.normMap (algebraMap K L)).range = Idele.box U)
    (hi : ∀ v, (U v).index = (z v).val.relDeg (algebraMap K L))
    (ho : ∀ v ∉ places K s, v.subgroup ≤ U v) :
    let k := ((Idele.diag (K := K)).range ⊔
      (Idele.normMap (algebraMap K L)).range).index
    k ≠ 0 ∧ Module.finrank K L ∣ k := by
  let H := (Idele.normMap (algebraMap K L)).range ⊓ Idele.restricted K s
  have hrepl : Idele.diag.range ⊔ (Idele.normMap (algebraMap K L)).range =
      H ⊔ Idele.diag.range := by
    rw [sup_comm]
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup inf_le_left le_rfl)
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,a,rfl⟩ := hc'.factor x
    rw [map_mul, diag_norm]
    exact mul_mem (mem_sup_left ⟨⟨_,rfl⟩, Idele.normMap_mem_restricted _ hy⟩)
      (mem_sup_right ⟨_,rfl⟩)
  have ht : Idele.tail (places K s) ≤ H := by
    intro x hx
    refine ⟨?_, (Idele.mem_tail.mp hx).1⟩
    rw [hu]
    apply Idele.mem_box.mpr
    obtain ⟨h₁,h₂⟩ := Idele.mem_tail_iff.mp hx
    intro v
    by_cases hv : v ∈ places K s
    · rw [h₂ v hv]; exact one_mem _
    exact ho v hv (h₁ v)
  have hf := places_finite (K := K) hs
  let V := Subgroup.pi Set.univ (fun v : places K s ↦ U v.val)
  have hp : H.comap (Idele.packs _ hf) = V := by
    ext x
    rw [Subgroup.mem_comap, show H = Idele.box U ⊓ Idele.restricted K s from by rw [← hu],
      Subgroup.mem_inf, and_iff_left (Idele.packs_mem_level _ x), Idele.mem_box]
    constructor
    · intro h v _
      specialize h v.val
      rwa [Idele.packs_of_mem _ _ v.property] at h
    · intro h v
      by_cases hv : v ∈ places K s
      · rw [Idele.packs_of_mem _ _ hv]
        exact h ⟨_,hv⟩ trivial
      · rw [Idele.packs_of_notMem _ _ hv]
        exact one_mem _
  rw [hrepl, hc.ray_index hs ht inf_le_right, hp]
  let D := (Idele.block (places K s)).comp Idele.diag
  let W := (SUnits K s).map D
  let j := D.comp (SUnits K s).subtype
  have hW : j.range = W := by
    simp [j, W, MonoidHom.range_comp]
  have hd : V.relIndex W ∣ (SUnits.norm (S := s) (L := L) K).range.index := by
    rw [← hW, ← index_comap]
    apply index_dvd_of_le
    rintro _ ⟨a,rfl⟩ v _
    have : Idele.diag (SUnits.norm K a).val ∈ Idele.box U := by
      rw [← hu]
      exact ⟨_, diag_norm a.val⟩
    exact (Idele.mem_box.mp this) v.val
  let := hf.fintype
  have hv : V.index = ∏ v : places K s, (z v.val).val.relDeg (algebraMap K L) := by
    simp [V, index_pi_dep, hi]
  have e := relIndex_mul_index (show V ≤ V ⊔ W from le_sup_left)
  rw [relIndex_sup_left, hv] at e
  have nz : V.relIndex W ≠ 0 ∧ (V ⊔ W).index ≠ 0 :=
    mul_ne_zero_iff.mp (e.symm ▸ Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ (relDeg_pos _ _).ne'))
  refine ⟨nz.2, ?_⟩
  change _ ∣ (V ⊔ W).index
  apply (mul_dvd_mul_iff_left nz.1).mp
  rw [e, ← index_sunits hs hc he (fun v ↦ z v.val)]
  exact mul_dvd_mul_right hd _

/-- Assembly from local inputs. -/
public lemma lower_of_local
    (open_local : ∀ v w (h : (w : Place L).comap (algebraMap K L) = v),
      IsOpen ((normMap h).range : Set v.Completionˣ))
    (index_local : ∀ v w (h : (w : Place L).comap (algebraMap K L) = v)
      [IsCyclic (MulAction.stabilizer Gal(L/K) w)],
      (normMap h).range.index = w.relDeg (algebraMap K L))
    (units_unram : ∀ (v : FinPlace K) (w : FinPlace L)
      (h : (fin w).comap (algebraMap K L) = fin v),
      w.relE (algebraMap K L) = 1 →
      (fin v).subgroup ≤ (normMap h).range)
    (ck : ∃ s : Set Nat.Primes, s.Finite ∧ Idele.Clears K s)
    (cl : ∃ s : Set Nat.Primes, s.Finite ∧ Idele.Clears L s) :
    NormBoundAt K L := by
  obtain ⟨k,hfk,hck⟩ := ck
  obtain ⟨l,hfl,hcl⟩ := cl
  let r := {w : FinPlace L | w.relE (algebraMap K L) ≠ 1}
  have hr : r.Finite := FinPlace.eventually_relE _
  let s := k ∪ l ∪ FinPlace.resPrime '' r
  have hs := (hfk.union hfl).union (hr.image FinPlace.resPrime)
  have he (w : FinPlace L) (hw : w.resPrime ∉ s) : w.relE (algebraMap K L) = 1 :=
    by_contra fun h ↦ hw (.inr ⟨w,h,rfl⟩)
  let z (v) : Above (algebraMap K L) v := Classical.ofNonempty
  let U v := (normMap (z v).property).range
  have hu : (Idele.normMap (algebraMap K L)).range = Idele.box U := by
    ext x
    rw [mem_norm_id, Idele.mem_box]
    refine ⟨fun h v ↦ h _ _ (z v).property, fun h v w hv ↦ ?_⟩
    rw [range_normMap_eq hv (z v).property]
    exact h v
  have ho (v) (hv : v ∉ places K s) : v.subgroup ≤ U v := by
    obtain (_|v) := v
    · exact (hv trivial).elim
    unfold U
    obtain ⟨w,hw⟩ := FinPlace.comap_surjective (algebraMap K L) v
    rw [range_normMap_eq (z (fin v)).property (FinPlace.over hw)]
    refine units_unram _ _ _ (he w ?_)
    rw [← FinPlace.resPrime_comap (algebraMap K L), hw]
    exact hv
  refine ⟨?_, mem_norm_id, ?_, index_local⟩
  · rw [hu]
    exact Idele.isOpen_box (fun v ↦ open_local _ _ _)
      ((places_finite hs).eventually_cofinite_notMem.mono ho)
  intro _
  exact global_index hs (hck.mono (fun _ h ↦ .inl (.inl h)))
    (hcl.mono (fun _ h ↦ .inl (.inr h))) he z U hu (fun v ↦ index_local _ _ _) ho


public theorem NormBound.assemblyStep : NormBound := by
  intro K L _ _ _ _ _ _
  refine lower_of_local ?_ ?_ ?_ (Idele.exists_clears K) (Idele.exists_clears L)
  · rintro v (w|w) h <;> subst v
    · exact Infinity.isOpen_range_normMap rfl
    · exact open_fin_norm rfl
  · rintro v (w|w) h inst <;> subst v
    · exact Infinity.index_range_normMap rfl
    · exact index_fin_norm rfl
  · intro v w h he x hx
    have := FinPlace.isCyclic_stabilizer he
    rw [norm_iff_unram_of_isCyclic h he x, Idele.mem_subgroup_ord.mpr hx]
    exact dvd_zero _

end OAI.NumberTheory.Transcendence.Arith.CFT
