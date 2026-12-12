module

public import OAI.NumberTheory.Transcendence.Arith.Adele.Ray
public import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

/-!
# Functoriality of ideles

* `map` (extension): covariant, placewise.
* `normMap` (norm): contravariant, product over places above.
* Their functoriality, continuity, interaction with single-place
  elements; projection formula; action on level subgroups.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]
variable {v : Place K} {w : Place L}

namespace Place
variable {i : K →+* L}

lemma mapUnits_mem (h : w.comap i = v) (x : v.Completionˣ) :
    mapUnits h x ∈ w.subgroup ↔ x ∈ v.subgroup := by
  subst v
  rw [mem_subgroup, mem_subgroup, isInf_comap, norm_mapUnits]

lemma normMap_mem (h : w.comap i = v) (y : w.Completionˣ) :
    normMap h y ∈ v.subgroup ↔ y ∈ w.subgroup := by
  subst v
  rw [mem_subgroup, mem_subgroup, isInf_comap, norm_normMap,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) (relDeg_pos _ _).ne']

end Place

namespace Idele

variable (i : K →+* L)

def map : Idele K →* Idele L :=
  RestrictedProduct.mapAlongMonoidHom (fun v : Place K => v.Completionˣ)
    (fun w : Place L => w.Completionˣ) (Place.comap i) (Place.tendsto_comap i)
    (fun _ => Place.mapUnits rfl)
    (.of_forall fun _ _ => (Place.mapUnits_mem rfl _).mpr)

lemma map_apply (x : Idele K) (w : Place L) :
    map i x w = Place.mapUnits (i := i) rfl (x (w.comap i)) := rfl

variable {i} in
lemma map_apply_of (h : w.comap i = v) (x : Idele K) :
    map i x w = Place.mapUnits h (x v) := by subst v; rfl

lemma map_injective : Function.Injective (map i) := by
  intro x y he
  apply ext
  intro v
  let z := Classical.ofNonempty (α := Place.Above i v)
  apply Place.mapUnits_injective z.property
  rw [← map_apply_of, ← map_apply_of, he]

lemma continuous_map : Continuous (map i) :=
  RestrictedProduct.mapAlong_continuous
    (fun v : Place K => v.Completionˣ) (fun w : Place L => w.Completionˣ)
    (A₁ := fun v : Place K => v.subgroup) (A₂ := fun w : Place L => w.subgroup)
    (Place.comap i) (Place.tendsto_comap i)
    (fun _ => Place.mapUnits rfl)
    (.of_forall fun _ _ => (Place.mapUnits_mem rfl _).mpr)
    (fun _ => Place.continuous_mapUnits rfl)

@[simp] lemma map_diag (a : Kˣ) :
    map i (diag a) = diag (Units.map i.toMonoidHom a) :=
  ext fun w => Place.mapUnits_algebraUnits (i := i) (w := w) rfl a

@[simp] lemma map_id : map (RingHom.id K) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro x
  apply ext
  intro v
  rw [map_apply_of v.comap_id, Place.mapUnits_id]
  rfl

lemma map_comp (j : L →+* M) : map (j.comp i) = (map j).comp (map i) := by
  apply MonoidHom.ext
  intro x
  apply ext
  intro u
  rw [map_apply_of (Place.comap_comp ..), MonoidHom.comp_apply, map_apply, map_apply]
  exact Place.mapUnits_comp rfl rfl _

lemma map_single (v : Place K) (a : v.Completionˣ) :
    map i (single v a) = ∏ z : Place.Above i v, single z.val (Place.mapUnits z.property a) := by
  apply ext
  intro w
  rw [prod_apply]
  by_cases hw : w.comap i = v
  · rw [map_apply_of hw, single_same,
      Finset.prod_eq_single_of_mem (⟨w, hw⟩ : Place.Above i v) (Finset.mem_univ _)]
    · exact (single_same w _).symm
    intro z _ hne
    exact single_ne (fun e => hne (Subtype.ext e.symm)) _
  · rw [map_apply, single_ne hw, map_one]
    refine (Finset.prod_eq_one (fun z _ => single_ne ?_ _)).symm
    rintro rfl
    exact hw z.property

def normMap : Idele L →* Idele K where
  toFun y := ⟨fun v => ∏ z : Place.Above i v, Place.normMap z.property (y z.val),
    (Place.eventually_above i y.2).mono fun v hv =>
      v.subgroup.prod_mem (fun z _ => (Place.normMap_mem _ _).mpr (hv z))⟩
  map_one' := ext fun _ => Finset.prod_eq_one (fun _ _ => map_one _)
  map_mul' y z := ext fun v => by
    change (∏ w : Place.Above i v, Place.normMap w.property ((y * z) w.val)) = _ * _
    simp only [RestrictedProduct.mul_apply, map_mul, Finset.prod_mul_distrib]
    rfl

lemma normMap_apply (y : Idele L) (v : Place K) :
    normMap i y v = ∏ z : Place.Above i v, Place.normMap z.property (y z.val) := rfl

lemma normMap_apply_fin (y : Idele L) (v : FinPlace K) :
    normMap i y (.fin v) =
      ∏ z : FinPlace.Above i v, Place.normMap (FinPlace.over z.property) (y (.fin z.val)) :=
  ((FinPlace.aboveEquiv i v).prod_comp (fun w => Place.normMap w.property (y w.val))).symm

variable {i} in
lemma normMap_apply_of (h : w.comap i = v) (uniq : ∀ z, z.comap i = v → z = w) (y : Idele L) :
    normMap i y v = Place.normMap h (y w) := by
  rw [normMap_apply, Finset.prod_eq_single_of_mem (⟨w, h⟩ : Place.Above i v)
    (Finset.mem_univ _)]
  exact fun z _ hne => (hne (Subtype.ext (uniq _ z.property))).elim

variable {i} in
lemma normMap_single (h : w.comap i = v) (y : w.Completionˣ) :
    normMap i (single w y) = single v (Place.normMap h y) := by
  apply ext
  intro u
  rw [normMap_apply]
  rcases eq_or_ne u v with rfl | hne
  · rw [Finset.prod_eq_single_of_mem (⟨w, h⟩ : Place.Above i u) (Finset.mem_univ _)]
    · simp
    intro z _ hne
    rw [single_ne (fun e => hne (Subtype.ext e)), map_one]
  rw [single_ne hne]
  refine Finset.prod_eq_one fun z _ => ?_
  have : z.val ≠ w := by rintro rfl; exact hne (z.property.symm.trans h)
  rw [single_ne this, map_one]

lemma normMap_apply_mem (y : Idele L) {v : Place K}
    (hy : ∀ w : Place.Above i v, y w.val ∈ w.val.subgroup) :
    normMap i y v ∈ v.subgroup :=
  v.subgroup.prod_mem (fun w _ => (Place.normMap_mem w.property _).mpr (hy w))

lemma continuous_normMap : Continuous (normMap i) := by
  refine continuous_iff_continuousAt.mpr fun y => tendsto_iff.mpr ⟨fun v => ?_, ?_⟩
  · simp only [normMap_apply]
    exact (continuous_finsetProd _ (fun w _ =>
      (Place.continuous_normMap _).comp (continuous_eval w.val))).tendsto y
  · obtain ⟨-, S, hs, he⟩ := tendsto_iff.mp (tendsto_id (x := 𝓝 y))
    exact ⟨_, Place.eventually_above i (show ∀ᶠ w in cofinite, w ∈ S from hs),
      he.mono fun z hz _ hv => normMap_apply_mem i z (fun w => hz _ (hv w))⟩

@[simp] lemma normMap_id : normMap (RingHom.id K) = MonoidHom.id _ := by
  refine hom_ext (continuous_normMap _) continuous_id ?_
  intro v x
  rw [normMap_single v.comap_id, Place.normMap_id]; rfl

lemma normMap_comp (j : L →+* M) :
    normMap (j.comp i) = (normMap i).comp (normMap j) := by
  refine hom_ext (continuous_normMap _) ((continuous_normMap _).comp (continuous_normMap _)) ?_
  intro v x
  rw [MonoidHom.comp_apply, normMap_single (Place.comap_comp ..), normMap_single rfl,
    normMap_single rfl, ← Place.normMap_comp]

lemma normMap_equiv (e : K ≃+* L) :
    normMap e.toRingHom = map e.symm.toRingHom := by
  apply MonoidHom.ext
  intro y
  apply ext
  intro v
  let w : Place.Above e.toRingHom v := Classical.ofNonempty
  have hu (z) (hz : Place.comap e.toRingHom z = v) : z = w.val :=
    congrArg Subtype.val (Subsingleton.elim (⟨z, hz⟩ : Place.Above e.toRingHom v) w)
  rw [normMap_apply_of w.property hu, Place.normMap_equiv e,
    map_apply_of (Place.comap_symm_eq e w.property)]

lemma map_equiv (e : K ≃+* L) :
    map e.toRingHom = normMap e.symm.toRingHom :=
  (normMap_equiv e.symm).symm

lemma normMap_mapEquiv {F : Type*} [Field F] [NumberField F]
    (j : M →+* F) (e : K ≃+* M) (e' : L ≃+* F)
    (h : ∀ x, j (e x) = e' (i x)) (y : Idele L) :
    normMap j (map e'.toRingHom y) = map e.toRingHom (normMap i y) := by
  have he : e'.symm.toRingHom.comp j = i.comp e.symm.toRingHom := by
    refine RingHom.ext fun z => e'.injective ?_
    change e' (e'.symm (j z)) = e' (i (e.symm z))
    rw [← h, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  rw [map_equiv, map_equiv e, ← MonoidHom.comp_apply, ← normMap_comp, he, normMap_comp]
  rfl

lemma normMap_map (L : Type*) [Field L] [NumberField L] [Algebra K L] (x : Idele K) :
    normMap (algebraMap K L) (map (algebraMap K L) x) =
      x ^ Module.finrank K L := by
  apply ext
  intro v
  rw [normMap_apply, pow_apply, ← Place.sum_relDeg K L v, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [map_apply_of w.property, Place.normMap_mapUnits]

lemma map_mem_level (S : Set (Place K)) (x : Idele K) :
    map i x ∈ level (Place.comap i ⁻¹' S) ↔ x ∈ level S := by
  simp only [mem_level, Set.mem_preimage, map_apply, Place.mapUnits_mem]
  symm
  exact (Place.comap_surjective i).forall

lemma normMap_mem_level {S : Set (Place K)} {y : Idele L}
    (hy : y ∈ level (Place.comap i ⁻¹' S)) : normMap i y ∈ level S :=
  mem_level.mpr fun _ hv => normMap_apply_mem i y
    (fun w => mem_level.mp hy w.val (fun h => hv (w.property ▸ h)))

lemma map_mem_tail (S : Set (Place K)) (x : Idele K) :
    map i x ∈ tail (Place.comap i ⁻¹' S) ↔ x ∈ tail S := by
  simp only [mem_tail_iff, Set.mem_preimage, map_apply, Place.mapUnits_mem,
    map_eq_one_iff _ (Place.mapUnits_injective _)]
  symm
  exact and_congr (Place.comap_surjective i).forall (Place.comap_surjective i).forall

lemma normMap_mem_tail {S : Set (Place K)} {y : Idele L}
    (hy : y ∈ tail (Place.comap i ⁻¹' S)) : normMap i y ∈ tail S := by
  rw [mem_tail_iff] at hy ⊢
  refine ⟨fun v => normMap_apply_mem i y (fun w => hy.1 _), fun v hv => ?_⟩
  rw [normMap_apply]
  refine Finset.prod_eq_one fun w _ => ?_
  rw [hy.2 w.val (show _ ∈ S by rw [w.property]; exact hv), map_one]

lemma preimage_places (s : Set Nat.Primes) :
    Place.comap i ⁻¹' (places K s) = places L s :=
  Set.ext fun w => comap_mem_places i w

lemma map_mem_restricted (s : Set Nat.Primes) (x : Idele K) :
    map i x ∈ restricted L s ↔ x ∈ restricted K s := by
  rw [restricted, ← preimage_places i s, map_mem_level]

lemma normMap_mem_restricted {s : Set Nat.Primes} {y : Idele L}
    (hy : y ∈ restricted L s) : normMap i y ∈ restricted K s :=
  normMap_mem_level i (preimage_places i s ▸ hy)

section Galois

variable [Algebra K L]

/-- Transport via field automorphisms. This is not a pointwise action on the
restricted product: it also permutes the places. -/
instance : MulDistribMulAction Gal(L/K) (Idele L) where
  smul g := map (g : L →+* L)
  one_smul _ := DFunLike.congr_fun map_id _
  mul_smul g h y := DFunLike.congr_fun (map_comp (h : L →+* L) (g : L →+* L)) y
  smul_mul g := map_mul (map (g : L →+* L))
  smul_one g := map_one (map (g : L →+* L))

instance : ContinuousConstSMul Gal(L/K) (Idele L) where
  continuous_const_smul g := continuous_map (g : L →+* L)

variable (g : Gal(L/K))

omit [NumberField K] in
lemma smul_def (y : Idele L) : g • y = map (g : L →+* L) y := rfl

omit [NumberField K] in
lemma smul_apply (y : Idele L) (w : Place L) :
    (g • y) (g • w) = Place.mapUnits (Place.comap_smul_self g w) (y w) :=
  map_apply_of _ _

omit [NumberField K] in
lemma smul_diag (a : Lˣ) : g • diag a = diag (g • a) :=
  map_diag (g : L →+* L) a

omit [NumberField K] in
lemma smul_mem_restricted (s : Set Nat.Primes) (y : Idele L) :
    g • y ∈ restricted L s ↔ y ∈ restricted L s :=
  map_mem_restricted (g : L →+* L) s y

lemma smul_map (x : Idele K) :
    g • map (algebraMap K L) x = map (algebraMap K L) x := by
  have he : (g : L →+* L).comp (algebraMap K L) = algebraMap K L := RingHom.ext g.commutes
  rw [smul_def, ← MonoidHom.comp_apply, ← map_comp, he]

lemma normMap_smul (y : Idele L) :
    normMap (algebraMap K L) (g • y) = normMap (algebraMap K L) y := by
  have he : g.toRingEquiv.symm.toRingHom.comp (algebraMap K L) = algebraMap K L :=
    RingHom.ext g.symm.commutes
  change normMap _ (map g.toRingEquiv.toRingHom y) = _
  rw [map_equiv, ← MonoidHom.comp_apply, ← normMap_comp, he]

end Galois

lemma map_single_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v)
    (a : v.Completionˣ) :
    map e.toRingHom (single v a) = single w (Place.mapUnits h a) := by
  rw [map_equiv, normMap_single (Place.comap_symm_eq e h), Place.mapUnits_equiv e h]

omit [NumberField K] in
lemma smul_single [Algebra K L] (g : Gal(L/K)) (w : Place L) (a : w.Completionˣ) :
    g • single w a = single (g • w) (Place.mapUnits (Place.comap_smul_self g w) a) :=
  map_single_equiv g.toRingEquiv _ _

end Idele
end OAI.NumberTheory.Transcendence.Arith
