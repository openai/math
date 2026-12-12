module

public import OAI.NumberTheory.Transcendence.Arith.Local.Place
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! # Globalizing a local Galois representation -/

public section

namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Local

/-- A finite quotient of a local Galois group extends to a suitable open subgroup of Gℚ.
In the resulting number field the local completion remains unchanged. -/
lemma globalize {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    {H : Subgroup (GQp p)} (hH : IsOpen (H : Set (GQp p)))
    {A : Type*} [Group A] [TopologicalSpace A]
    (χ : H →* A) (hχ : IsOpen (χ.ker : Set H)) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (e : H = localGal K ι)
      (F : GK K →ₜ* A), ∀ h : H, F (resK K ι (Subgroup.inclusion e.le h)) = χ h := by
  let D := χ.ker.map H.subtype
  have hD : IsOpen (D : Set (GQp p)) :=
    hH.isOpenMap_subtype_val _ hχ
  obtain ⟨U, ho, hu⟩ := (isClosedEmbedding_resQ ι).isInducing.isOpen_iff.mp hD
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho
    (by rw [← map_one (resQ ι)]
        show 1 ∈ (resQ ι) ⁻¹' U; rw [hu]; exact D.one_mem)
  let q := QuotientGroup.mk' N.toSubgroup
  let f := q.comp (resQ ι)
  have hf : f.ker ≤ D := fun g hg => hu.subset
    (hN ((QuotientGroup.eq_one_iff _).mp hg))
  let t := f.comp H.subtype
  have cq : Continuous q := QuotientGroup.continuous_mk
  obtain ⟨K, hK, hk⟩ := exists_GK_eq (t.range.comap q) (by
    rw [Subgroup.coe_comap]
    exact (isOpen_discrete _).preimage cq)
  have e : H = localGal K ι := by
    ext g
    rw [mem_localGal, hk]
    constructor
    · exact fun hg => ⟨⟨_, hg⟩, rfl⟩
    rintro ⟨h, he : f h = f g⟩
    have hm := hf (show (h : GQp p)⁻¹ * g ∈ f.ker from by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel])
    have : D ≤ H := by rintro _ ⟨x, _, rfl⟩; exact x.prop
    simpa using H.mul_mem h.prop (this hm)
  have ht : t.rangeRestrict.ker ≤ χ.ker := by
    intro g hg
    obtain ⟨x, hx, hxg⟩ := hf (show (g : GQp p) ∈ f.ker from congrArg Subtype.val hg)
    rwa [← show x = g from Subtype.ext hxg]
  obtain ⟨φ, hφ⟩ := (t.rangeRestrict.liftOfSurjective
    t.rangeRestrict_surjective).symm.surjective ⟨χ, ht⟩
  have eq : φ.comp t.rangeRestrict = χ := congrArg Subtype.val hφ
  let l := (q.comp (GK K).subtype).codRestrict t.range (fun g => hk.le g.prop)
  exact ⟨K, hK, e, ⟨φ.comp l, (continuous_of_discreteTopology (f := φ)).comp
      ((cq.comp continuous_subtype_val).subtype_mk _)⟩, fun h => DFunLike.congr_fun eq h⟩

end OAI.NumberTheory.Transcendence.Arith.CFT
