module

public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.Finite

import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.ContinuousOpen
import OAI.NumberTheory.Langlands.WD.ScaleN

/-!
# Finite projective image
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

open ArithmeticGeometry.Langlands
open Module FRep

section
variable {k : Type} [Field k]

private lemma scalar {V : Type} [AddCommGroup V] [Module k V] (A : End k V)
    (h : ∀ B, B * A = A * B) : ∃ a : k, A = a • 1 := by
  obtain ⟨a,_,e⟩ := End.mem_center_iff.mp (Semigroup.mem_center_iff.mpr h)
  exact ⟨a,e⟩

variable {G : Type} [Group G] (X : FRep k G)

private lemma adjoint_zero (g : G) :
    (X.linHom X).ρ g = 1 ↔ ∃ a : kˣ, X.ρ g = (a : k) • 1 := by
  have hg : X.ρ g⁻¹ * X.ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  constructor
  · intro h
    obtain ⟨a,e⟩ := scalar (X.ρ g) fun B => by
      have he : X.ρ g * B * X.ρ g⁻¹ = B := LinearMap.congr_fun h B
      simpa only [mul_assoc, hg, mul_one] using congrArg (· * X.ρ g) he.symm
    by_cases ha : a = 0
    · rw [ha, zero_smul] at e
      rw [e, mul_zero] at hg
      exact ⟨1, by rw [Units.val_one, one_smul, e]; exact hg⟩
    · exact ⟨Units.mk0 _ ha,e⟩
  · rintro ⟨a,e⟩
    apply LinearMap.ext
    intro B
    change End k X at B
    change X.ρ g * B * X.ρ g⁻¹ = B
    rw [show X.ρ g * B = B * X.ρ g by rw [e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one],
      mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

private lemma adjoint (g h : G) :
    (X.linHom X).ρ g = (X.linHom X).ρ h ↔ ∃ a : kˣ, X.ρ g = (a : k) • X.ρ h := by
  constructor
  · intro e
    obtain ⟨a,ha⟩ := (adjoint_zero X (g*h⁻¹)).mp (by rw [map_mul,e,← map_mul,mul_inv_cancel,map_one])
    exact ⟨a, by rw [← inv_mul_cancel_right g h, map_mul, ha, smul_mul_assoc, one_mul]⟩
  · rintro ⟨a,e⟩
    have ha := (adjoint_zero X (g*h⁻¹)).mpr ⟨a, by
      rw [map_mul,e,smul_mul_assoc,← map_mul,mul_inv_cancel,map_one]⟩
    rw [← inv_mul_cancel_right g h, map_mul, ha, one_mul]

private lemma projective_iff :
    X.ProjectivelyFinite ↔ (Set.range (X.linHom X).ρ).Finite := by
  constructor
  · rintro ⟨s,hs⟩
    refine (s.finite_toSet.image (X.linHom X).ρ).subset ?_
    rintro _ ⟨g,rfl⟩
    obtain ⟨h,hh,e⟩ := hs g
    exact ⟨h,hh, ((adjoint X g h).mpr e).symm⟩
  · intro hf
    let f := (X.linHom X).ρ
    have := hf.fintype
    refine ⟨(Set.finite_range (Function.invFun f ∘ (Subtype.val : Set.range f → _))).toFinset,
      fun g => ?_⟩
    exact ⟨_, (Set.Finite.mem_toFinset _).mpr ⟨⟨_,g,rfl⟩,rfl⟩,
      (adjoint X _ _).mp (Function.invFun_eq (f := (f : G → _)) ⟨g,rfl⟩).symm⟩

private lemma semisimple [CharZero k] (h : (Set.range (X.linHom X).ρ).Finite)
    (g : G) : End.IsSemisimple (X.ρ g) := by
  obtain ⟨n,hn,he⟩ : ∃ n : ℕ, 0 < n ∧ (X.linHom X).ρ (g^n) = 1 := by
    obtain ⟨m,n,ne,e⟩ : ∃ m n : ℕ, m ≠ n ∧ (X.linHom X).ρ (g^m) = (X.linHom X).ρ (g^n) := by
      obtain ⟨m,_,n,_,mn,e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
        (f := fun m : ℕ => (X.linHom X).ρ (g^m)) (fun _ _ => Set.mem_range_self _) h
      exact ⟨m,n,mn,e⟩
    wlog hm : n < m generalizing m n
    · exact this n m ne.symm e.symm (by omega)
    exact ⟨m-n, by omega, by rw [pow_sub g hm.le, map_mul,e,←map_mul,mul_inv_cancel,map_one]⟩
  obtain ⟨a,ha⟩ := (adjoint_zero X _).mp he
  apply End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (a : k) (show (n:k) ≠ 0 from by exact_mod_cast hn.ne') a.ne_zero).squarefree
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ← map_pow, ha,
    Algebra.algebraMap_eq_smul_one, sub_self]

private lemma finite_iso (Y : FRep k G) (e : X.Iso Y) (h : (Set.range Y.ρ).Finite) :
    (Set.range X.ρ).Finite := by
  obtain ⟨e⟩ := e
  refine (h.image e.toLinearEquiv.symm.conj).subset ?_
  rintro _ ⟨g,rfl⟩
  refine ⟨_, Set.mem_range_self g, LinearMap.ext fun x => ?_⟩
  exact e.toLinearEquiv.symm_apply_eq.mpr (e.isIntertwining _ _ g x).symm

private lemma monodromy [CharZero k] [TopologicalSpace G] [WeilDegree G]
    (D : WD k G) (h : (D.linHom D).N = 0) :
    D.N = 0 := by
  obtain ⟨a,ea⟩ := scalar D.N fun B => by
    exact (sub_eq_zero.mp (LinearMap.congr_fun h B)).symm
  obtain ⟨n,hn⟩ := D.nilpotent
  rw [ea, smul_pow, one_pow, smul_eq_zero] at hn
  rw [ea, smul_eq_zero]
  exact hn.imp (fun h => by_contra fun ne => pow_ne_zero _ ne h) id

end

variable [PeriodRings] [LocalWDData] [GeoAPI] [LocalWDTheory]
  [GoodPrimeConsequences] [PNT.FrobeniusDensity] [GeoInertiaAPI] [UnramifiedComparison]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)}

open Multiset

public theorem image (hx : X.Geometric) : HodgeImage X where
  finite := ht_constant_iff_finite hx
  proj := by
    rw [projective_iff, ← ht_zero_iff_finite (hx.linHom hx), HTRange]
    refine forall_congr' fun τ => ?_
    rw [← (X.dual_tensor_hom X).ht, hx.dual.ht_tensor hx, hx.ht_dual, ← hx.ht_card τ]
    constructor
    · intro h
      rcases eq_or_ne (X.ht τ) 0 with he|he
      · exact ⟨0,by rw [he]; simp⟩
      obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero he
      refine ⟨a, eq_replicate_card.mpr fun b hb => ?_⟩
      have hm := h _ (mem_bind.mpr ⟨-a,mem_map_of_mem _ ha,mem_map_of_mem _ hb⟩)
      simp at hm
      omega
    · rintro ⟨a,he⟩
      intro i hi
      obtain ⟨n, ha, hb⟩ := mem_bind.mp hi
      rw [he] at ha hb
      obtain ⟨_,ha',rfl⟩ := mem_map.mp ha
      obtain ⟨_,hb',rfl⟩ := mem_map.mp hb
      rw [(mem_replicate.mp ha').2, (mem_replicate.mp hb').2]
      simp
  wd h v := by
    rw [projective_iff] at h
    have hl : (Set.range ((X.loc v).linHom (X.loc v)).ρ).Finite :=
      h.subset (by
        rintro _ ⟨g,rfl⟩
        refine ⟨v.loc.galMap g, LinearMap.ext fun f => ?_⟩
        change End (QpBar p) X at f
        change X.ρ _ * f * X.ρ (v.loc.galMap g)⁻¹ = X.ρ (v.loc.galMap g) * f * X.ρ (v.loc.galMap g⁻¹)
        rw [map_inv v.loc.galMap])
    obtain ⟨m,e⟩ := (((hx.loc v).linHom (hx.loc v)).isContinuous.openKer_of_finite hl).localWD_of_openKer
    have iso := (hx.loc v).localWD_linHom (hx.loc v)
    exact ⟨monodromy _ (iso.N_eq_zero_iff.mp m), semisimple _ (finite_iso _ _
      (iso.symm.r.trans e) (hl.subset (by rintro _ ⟨g,rfl⟩; exact ⟨_,rfl⟩)))⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Polygon
