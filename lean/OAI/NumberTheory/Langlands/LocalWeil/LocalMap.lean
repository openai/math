module

public import OAI.NumberTheory.Langlands.LocalWeil.Dense
public import OAI.NumberTheory.Langlands.ClosureHom.ArchTwist
public import OAI.NumberTheory.Langlands.DegreeMap
public import OAI.NumberTheory.Langlands.ClosureHom.Open

import OAI.NumberTheory.Langlands.Subgroup.IndexDense
import OAI.NumberTheory.Langlands.LocalWeil.Presentation

/-!
# Functoriality of local Weil groups

For a continuous field embedding, with specified lift on algebraic closures,
we fix a particular homomorphism on Weil groups.

* In the nonarchimedean case, this is pinned down by the Galois projection.
* In the archimedean case, the map on ℂˣ uses the orientation twist, and
  we send the standard chosen lift of conjugation to the standard chosen lift
  in the real-real case.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWeil

open Langlands

open Topology

variable {K L M : Type}
    [NontriviallyNormedField K] [LocalFld K]
    [NontriviallyNormedField L] [LocalFld L]
    [NontriviallyNormedField M] [LocalFld M]
    (f : ClosureHom K L) (hf : Continuous f.base)

structure Spec (u : LocalWeil L →ₜ* LocalWeil K) : Prop where
  gal (w) : toGalois K (u w) = f.galMap (toGalois L w)
  pos [IsArch K] [IsArch L] (z) :
    u (ofComplex L z) = ofComplex K (f.archTwistUnits z)
  neg [IsArch K] [IsArch L] : absDegree L = 1 → u (j L) = j K

section
include hf

section Arch

variable [IsArch K] [IsArch L]

omit [IsArch K] in
private theorem archGal_ne (h : absDegree L = 1) :
    f.galMap (AbsGal.archConj L) ≠ 1 :=
  fun e => AbsGal.archConj_ne_one h (f.injective_galMap (f.base.finite_of_continuous_local hf)
    (e.trans (map_one _).symm))

private theorem arch_real (h : absDegree L = 1) : absDegree K = 1 :=
  (absDegree_arch K).resolve_right fun h' =>
    archGal_ne f hf h (AbsGal.eq_one_of_complex h' _)

private theorem exists_spec_arch : ∃ u, Spec f u := by
  let p := (ofComplex K).toMonoidHom.comp f.archTwistUnits
  let g := if absDegree L = 1 then j K else 1
  have hg (h : absDegree L = 1) : g = j K := ite_eq_left h
  have hsq (h : absDegree L = 1) : g ^ 2 = p (-1) := by
    change _ = ofComplex K (f.archTwistUnits (-1))
    rw [hg h, j_sq (arch_real f hf h), f.archTwistUnits_neg, map_one]
  have hmul (h : absDegree L = 1) (z) : g * p z = p (star z) * g := by
    change g * ofComplex K (f.archTwistUnits z) =
      ofComplex K (f.archTwistUnits (star z)) * g
    rw [hg h, j_mul_ofComplex (arch_real f hf h), f.archTwistUnits_star hf]
  have hone (h : absDegree L = 2) : g = 1 := ite_eq_right (by rw [h]; decide)
  obtain ⟨u, hu', hj⟩ := exists_archLift L p g hsq hmul hone
  have hu (z) : u (ofComplex L z) = ofComplex K (f.archTwistUnits z) := hu' z
  have hc : Continuous u := by
    rw [continuous_arch_iff]
    simp_rw [hu]
    exact (ofComplex K).continuous.comp (f.continuous_archTwistUnits hf)
  refine ⟨⟨u, hc⟩, ?_⟩
  constructor
  · intro w
    change toGalois K (u w) = _
    induction w using arch_cases with
    | pos z => rw [hu, toGalois_ofComplex, toGalois_ofComplex, map_one]
    | neg h z =>
      rw [map_mul u, map_mul, map_mul (toGalois L), hu, hj, hg h,
        toGalois_ofComplex, toGalois_ofComplex, one_mul, one_mul,
        toGalois_j, toGalois_j]
      exact (AbsGal.eq_archConj_of_ne (archGal_ne f hf h)).symm
  · intro _ _ z
    exact hu z
  · intro _ _ h
    exact hj.trans (hg h)

end Arch

private theorem exists_spec : ∃ u, Spec f u := by
  rcases LocalFld.dichotomy K with hk | hk
  · have := (f.base.isArch_iff hf).mp hk
    exact exists_spec_arch f hf
  have := (f.base.ultra_iff hf).mp hk
  have h (w : LocalWeil L) : ∃ x : LocalWeil K,
      toGalois K x = f.galMap (toGalois L w) ∧ degree K x = degree L w ^ resDegree K L := by
    obtain ⟨x, hx, hd⟩ := exists_lift_na (f.galMap (toGalois L w))
      ((degree L w ^ resDegree K L).toAdd) (by
        rw [AbsGal.degree_galMap f hf, toAdd_pow, toAdd_pow, degree_toGalois]
        simp)
    exact ⟨x, hx, Multiplicative.toAdd.injective hd⟩
  choose u hu hd using h
  have hc : Continuous u := by
    apply (isClosedEmbedding_toGalois_degree K).isInducing.continuous_iff.mpr
    simp_rw [Function.comp_def, hu, hd]
    exact (f.galMap.continuous.comp (toGalois L).continuous).prodMk
      ((degree L).continuous.pow _)
  have hone : u 1 = 1 := injective_toGalois K (by rw [hu, map_one, map_one, map_one])
  have hmul (x y) : u (x * y) = u x * u y := injective_toGalois K (by
    rw [map_mul, hu, hu, hu, map_mul, map_mul])
  exact ⟨⟨⟨⟨u, hone⟩, hmul⟩, hc⟩, hu, fun {h} => (not_isArch K h).elim,
    fun {h} => (not_isArch K h).elim⟩

end

/-- Functorial embedding on Weil groups. -/
public def map : LocalWeil L →ₜ* LocalWeil K := (exists_spec f hf).choose

public theorem toGalois_map (w) :
    toGalois K (map f hf w) = f.galMap (toGalois L w) :=
  (exists_spec f hf).choose_spec.gal w

public theorem map_ofComplex [IsArch K] [IsArch L] (z) :
    map f hf (ofComplex L z) = ofComplex K (f.archTwistUnits z) :=
  (exists_spec f hf).choose_spec.pos z

public theorem map_j [IsArch K] [IsArch L] (h : absDegree L = 1) :
    map f hf (j L) = j K :=
  (exists_spec f hf).choose_spec.neg h

public theorem degree_map [IsUltrametricDist K] [IsUltrametricDist L] (w) :
    degree K (map f hf w) = degree L w ^ resDegree K L := by
  apply Multiplicative.toAdd.injective
  apply Int.cast_injective (α := ZHat)
  rw [← degree_toGalois, toGalois_map, AbsGal.degree_galMap f hf, toAdd_pow,
    degree_toGalois, toAdd_pow]
  simp

public theorem ntime_map (w) : ntime K (map f hf w) = ntime L w := by
  rcases LocalFld.dichotomy K with hk | hk
  · have := (f.base.isArch_iff hf).mp hk
    have hz (z) : ntime K (map f hf (ofComplex L z)) = ntime L (ofComplex L z) := by
      apply Multiplicative.toAdd.injective
      rw [map_ofComplex, ntime_ofComplex, ntime_ofComplex, f.coe_archTwistUnits, f.norm_archTwist hf]
    induction w using arch_cases with
    | pos z => exact hz z
    | neg h z => rw [map_mul, map_mul, hz, map_j f hf h, ntime_j, map_mul, ntime_j]
  · have := (f.base.ultra_iff hf).mp hk
    apply Multiplicative.toAdd.injective
    rw [ntime_apply_na, ntime_apply_na, f.base.local_resCard_eq hf, Nat.cast_pow,
      Real.log_pow, degree_map, toAdd_pow, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    rw [mul_comm (resDegree K L : ℝ), mul_assoc]

@[simp]
public theorem map_id_apply (w : LocalWeil K) :
    map (ClosureHom.id K) continuous_id w = w := by
  rcases LocalFld.dichotomy K with hk | hk
  · induction w using arch_cases with
    | pos z => erw [map_ofComplex, ClosureHom.id_archTwistUnits]
    | neg h z => erw [map_mul, map_ofComplex, ClosureHom.id_archTwistUnits, map_j _ _ h]
  · exact injective_toGalois K (by erw [toGalois_map, ClosureHom.id_galMap_apply])

public theorem map_comp_apply (g : ClosureHom L M) (hg : Continuous g.base) (w) :
    map (g.comp f) (hg.comp hf) w = map f hf (map g hg w) := by
  rcases LocalFld.dichotomy K with hk | hk
  · have hl := (f.base.isArch_iff hf).mp hk
    have := (g.base.isArch_iff hg).mp hl
    induction w using arch_cases with
    | pos z =>
      erw [map_ofComplex, map_ofComplex, map_ofComplex, f.comp_archTwistUnits_rev hf g hg]
    | neg h z =>
      erw [map_mul, map_mul, map_mul, map_ofComplex, map_ofComplex, map_ofComplex,
        f.comp_archTwistUnits_rev hf g hg, map_j _ _ h, map_j _ _ h,
        map_j _ _ (arch_real g hg h)]
  · exact injective_toGalois K (by erw [toGalois_map, toGalois_map, toGalois_map,
      ClosureHom.comp_galMap_apply])

public theorem injective_map : Function.Injective (map f hf) := by
  apply (injective_iff_map_eq_one (map f hf)).mpr
  intro w hw
  have hg : toGalois L w = 1 :=
    f.injective_galMap (f.base.finite_of_continuous_local hf)
      (by rw [← toGalois_map f hf, hw, map_one, map_one])
  rcases LocalFld.dichotomy L with hl | hl
  · have := (f.base.isArch_iff hf).mpr hl
    obtain ⟨z, rfl⟩ := (toGalois_eq_one_iff_arch L w).mp hg
    rw [map_ofComplex] at hw
    have hz : z = 1 := (f.archTwistUnits_involutive hf).injective
      (injective_ofComplex K (by rw [hw, map_one, map_one]))
    rw [hz, map_one]
  · exact injective_toGalois L (by rw [hg, map_one])

private theorem zhat_sat {r : ℕ} (hr : 0 < r) (z : ZHat) (d : ℤ)
    (h : r • z = (d : ZHat)) :
    ∃ n : ℤ, z = n := by
  have : NeZero r := ⟨hr.ne'⟩
  have hd : (r : ℤ) ∣ d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← map_intCast (ZHat.toZMod r), ← h,
      map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨n, rfl⟩ := hd
  refine ⟨n, nsmul_right_injective hr.ne' ?_⟩
  dsimp only
  rw [h, Int.cast_mul, Int.cast_natCast, nsmul_eq_mul]

public theorem map_pullback (w : LocalWeil K) (σ : AbsGal L) (h : toGalois K w = f.galMap σ) :
    ∃ x, map f hf x = w ∧ toGalois L x = σ := by
  rcases LocalFld.dichotomy K with hk | hk
  · have := (f.base.isArch_iff hf).mp hk
    obtain ⟨x, hx⟩ := surjective_toGalois_arch L σ
    obtain ⟨z, hz⟩ := (toGalois_eq_one_iff_arch K (w * (map f hf x)⁻¹)).mp (by
      rw [map_mul, map_inv, h, toGalois_map, hx, mul_inv_cancel])
    refine ⟨ofComplex L (f.archTwistUnits z) * x, ?_, ?_⟩
    · rw [map_mul, map_ofComplex, f.archTwistUnits_involutive hf z, hz, inv_mul_cancel_right]
    · rw [map_mul, toGalois_ofComplex, one_mul, hx]
  · have := (f.base.ultra_iff hf).mp hk
    have he := degree_toGalois w
    rw [h, AbsGal.degree_galMap f hf, toAdd_pow] at he
    obtain ⟨n, hn⟩ := zhat_sat (f.base.local_resDegree_pos hf) _ _ he
    obtain ⟨x, hx, -⟩ := exists_lift_na σ n hn
    exact ⟨x, injective_toGalois K (by rw [toGalois_map, hx, h]), hx⟩

public theorem range_map :
    (map f hf).toMonoidHom.range = f.range.comap (toGalois K).toMonoidHom := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (toGalois_map f hf x).symm⟩
  · rintro ⟨σ, h⟩
    obtain ⟨x, hx, -⟩ := map_pullback f hf w σ h.symm
    exact ⟨x, hx⟩

public theorem isOpenEmbedding_map : IsOpenEmbedding (map f hf) := by
  have hc : Continuous (map f hf) := (map f hf).continuous
  have ht : Continuous (ntime K) := (ntime K).continuous
  have heq : ntime K ∘ map f hf = ntime L := funext (ntime_map f hf)
  have hp := isProperMap_of_comp_of_t2 hc ht (by rw [heq]; exact isProperMap_ntime L)
  have he := IsClosedEmbedding.of_continuous_injective_isClosedMap hc (injective_map f hf) hp.isClosedMap
  refine ⟨he.isEmbedding, ?_⟩
  change IsOpen ((map f hf).toMonoidHom.range : Set (LocalWeil K))
  rw [range_map]
  exact (f.isOpen_range (f.base.finite_of_continuous_local hf)).preimage (toGalois K).continuous

public theorem index_map_eq :
    (map f hf).toMonoidHom.range.index = f.range.index := by
  rw [range_map]
  exact Subgroup.index_comap_of_denseRange _
    (f.isOpen_range (f.base.finite_of_continuous_local hf)) _ (denseRange_toGalois K)

public instance : (map f hf).toMonoidHom.range.FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, index_map_eq, ← Subgroup.finiteIndex_iff]
  exact Subgroup.finiteIndex_of_finite_quotient
    (H := (f.openRange (f.base.finite_of_continuous_local hf)).toSubgroup)

public theorem map_auto_apply_na [IsUltrametricDist K] (x w : LocalWeil K) :
    map (ClosureHom.auto (toGalois K x)) continuous_id w = x⁻¹ * w * x :=
  injective_toGalois K (by erw [toGalois_map, ClosureHom.auto_galMap_apply, map_mul, map_mul, map_inv])

private theorem map_auto_arch [IsArch K] (h : absDegree K = 1) (w : LocalWeil K) :
    map (ClosureHom.auto (AbsGal.archConj K)) continuous_id w = j K * w * (j K)⁻¹ := by
  let p := map (ClosureHom.auto (AbsGal.archConj K)) continuous_id
  have hz (z) : p (ofComplex K z) = j K * ofComplex K z * (j K)⁻¹ := by
    unfold p
    erw [map_ofComplex, j_mul_ofComplex h, mul_inv_cancel_right]
    congr 1
    apply Units.ext
    rw [ClosureHom.coe_archTwistUnits, ClosureHom.auto_archTwist h]
    rfl
  have hj : p (j K) = j K := map_j _ _ h
  change p w = _
  induction w using arch_cases with
  | pos z => exact hz z
  | neg _ z =>
    rw [map_mul, hz, hj, inv_mul_cancel_right, ← mul_assoc, mul_inv_cancel_right]

/-- When the change of lift comes from the image of a Weil element,
the map is induced by conjugation by *some* Weil lift of that Galois element.
In the nonarchimedean case, of course this is the given Weil element. -/
public theorem map_auto_inner (x : LocalWeil K) :
    ∃ y, toGalois K y = toGalois K x ∧
      ∀ w, map (ClosureHom.auto (toGalois K x)) continuous_id w = y⁻¹ * w * y := by
  rcases LocalFld.dichotomy K with hk | hk
  · by_cases hx : toGalois K x = 1
    · rw [hx]
      refine ⟨1, map_one _, fun w => ?_⟩
      rw [mul_one, inv_one, one_mul]
      exact map_id_apply w
    · have h : absDegree K = 1 :=
        (absDegree_arch K).resolve_right (fun e => hx (AbsGal.eq_one_of_complex e _))
      rw [AbsGal.eq_archConj_of_ne hx]
      refine ⟨(j K)⁻¹, ?_, fun w => ?_⟩
      · rw [map_inv, toGalois_j, AbsGal.arch_inv]
      · rw [map_auto_arch h, inv_inv]
  · exact ⟨x, rfl, map_auto_apply_na x⟩

end OAI.NumberTheory.Langlands.LocalWeil
