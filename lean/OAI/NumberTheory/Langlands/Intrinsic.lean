module

public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.PrimeLie
import OAI.NumberTheory.Langlands.PlacePt.PointRational
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.AbsGal.Unique
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Intrinsic labels

Recovery of the absolute value from its stabilizer, and separation.
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

lemma Prolong.gal_ne_one [StabProjection K] {v : FinPlace F}
    (P : Prolong K ι v) {z : ZF K ι} (hz : z ∈ P.D) (ht : z.1 ≠ 1) :
    ZF.gal K ι z ≠ 1 := by
  intro h
  have hw : P.toWeil ⟨z, hz⟩ = 1 := (P.toWeil_eq_iff ..).mpr (by simpa using h)
  exact ht (show P.time ⟨z, hz⟩ = 1 by rw [← P.ntime_toWeil, hw, map_one])

namespace PlacePt

open Langlands

variable {x y : PlacePt K} {z : TimeGroup K}

lemma abv_gal (hz : z ∈ x.D) (r : AlgClosure ℚ) :
    x.abv (TimeGroup.gal K z r) = x.abv r :=
  by simpa only [show z • x = x from hz] using x.abv_smul z r

theorem abv_unique_pt (hz : z ∈ x.D) (hg : TimeGroup.gal K z ≠ 1)
    {v : Place ℚ} {a : AbsoluteValue (AlgClosure ℚ) ℝ}
    (hv : ∀ r, a (algebraMap ℚ _ r) = v.abv r)
    (ha : ∀ r, a (TimeGroup.gal K z r) = a r) :
    x.abv = a :=
  AbsGal.abv_unique hg (fun r => (x.rational_abv r).symm) hv (abv_gal hz) ha

theorem abv_eq_of_mem_D (hx : z ∈ x.D) (hy : z ∈ y.D) (hg : TimeGroup.gal K z ≠ 1) :
    x.abv = y.abv := abv_unique_pt hx hg (fun r => (y.rational_abv r).symm) (abv_gal hy)

variable [StabProjection K]

theorem gal_ne_one (hz : z ∈ x.D) (ht : z.1 ≠ 1)
    {p : FinPlace ℚ} (hp : x.rational = p) : TimeGroup.gal K z ≠ 1 := by
  obtain ⟨P, rfl⟩ := Prolong.exists_pt (.id ℚ) _ x hp
  obtain ⟨w, rfl⟩ := ZF.subtype_surjective K (.id ℚ) z
  rw [← ZF.galMap_gal, ClosureHom.id_galMap_apply]
  exact P.gal_ne_one hz ht

theorem exists_gal_ne_one (x : PlacePt K) : ∃ z ∈ x.D, TimeGroup.gal K z ≠ 1 := by
  cases hv : x.rational with
  | finite p =>
    obtain ⟨z, hz, ht⟩ := (x.rational_times _).mp x.rational.period_mem_times
    rw [hv] at ht
    exact ⟨z, hz, gal_ne_one hz
      (fun h => (Place.finite_period_pos p).ne (by rw [← ht, h]; rfl)) hv⟩
  | infinite v =>
    obtain ⟨P, rfl⟩ := Prolong.exists_pt (.id ℚ) _ x hv
    obtain ⟨w, hw, -⟩ := P.exists_toGal_time_inf (AbsGal.archConj v.Comp) 1
    refine ⟨_, (show ZF.subtype K (.id ℚ) w ∈ _ from w.property), ?_⟩
    rw [← ZF.galMap_gal, ClosureHom.id_galMap_apply, ← P.galMap_toGal, hw,
      Ne, ← map_one P.loc.galMap, P.galMap_loc_injective.eq_iff]
    apply AbsGal.archConj_ne_one
    apply absDegree_eq_one_of_dense
    change DenseRange (Rat.castHom _)
    rw [Subsingleton.elim (Rat.castHom _) (algebraMap ℚ v.Comp)]
    exact v.toPlace.denseRange

/-- Recovery of the absolute value using only stabilizer and Galois projection. -/
theorem abv_unique {v : Place ℚ} {a : AbsoluteValue (AlgClosure ℚ) ℝ}
    (hv : ∀ r, a (algebraMap ℚ _ r) = v.abv r)
    (ha : ∀ z ∈ x.D, ∀ r, a (TimeGroup.gal K z r) = a r) :
    x.abv = a := by
  obtain ⟨z, hz, hg⟩ := x.exists_gal_ne_one
  exact abv_unique_pt hz hg hv (ha z hz)

theorem rational_eq_of_mem_D (hx : z ∈ x.D) (hy : z ∈ y.D) (ht : z.1 ≠ 1) :
    x.rational = y.rational := by
  by_cases hg : TimeGroup.gal K z = 1
  · cases hp : x.rational with
    | finite => exact (gal_ne_one hx ht hp hg).elim
    | infinite v =>
      cases hq : y.rational with
      | finite => exact (gal_ne_one hy ht hq hg).elim
      | infinite w => rw [Subsingleton.elim v w]
  · exact place_eq_of_abv_eq (abv_eq_of_mem_D hx hy hg) (.id ℚ)

open _root_.Filter _root_.Topology

theorem eq_one_of_mem_D [PrimeDistribution K] (h : ∀ x : PlacePt K, z ∈ x.D) :
    z = 1 := by
  have ht : z.1 = 1 := by
    by_contra hn
    obtain ⟨p, q, hne⟩ := exists_pair_ne (FinPlace ℚ)
    obtain ⟨x, hx⟩ := place_surjective K (.id ℚ) p
    obtain ⟨y, hy⟩ := place_surjective K (.id ℚ) q
    exact hne (Place.finite.inj (hx.symm.trans ((rational_eq_of_mem_D (h x) (h y) hn).trans hy)))
  refine Prod.ext ht ?_
  by_contra hn
  have : {z.2}ᶜ ∈ 𝓝 1 := isOpen_compl_singleton.mem_nhds (Ne.symm hn)
  obtain ⟨p, hp⟩ := (eventually_goodPrime this).exists
  obtain ⟨x, hx⟩ := place_surjective K (.id ℚ) p
  exact hp x hx z.2 (by rw [← ht]; exact h x) rfl

instance [PrimeDistribution K] : FaithfulSMul (TimeGroup K) (PlacePt K) :=
  ⟨fun {a b} h => inv_mul_eq_one.mp (eq_one_of_mem_D fun x => (mem_D ..).mpr
    (by rw [mul_smul, ← h, inv_smul_smul]))⟩

end PlacePt
end OAI.NumberTheory.Langlands
