module

public import OAI.NumberTheory.Langlands.LatticeModifications.Return.ColengthOneCriterion
public import OAI.NumberTheory.Langlands.LatticeModifications.Areas.IncidenceLoss

public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.FieldTheory.Finite.GaloisField

/-! # The hyperplane of modifications; conjugate lines -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Hyperplane

open scoped Pointwise
open Module

variable {k : Type} [Field k] {E : Type} [AddCommGroup E] [Module k E]

/-- Hyperplane condition after any affine base change. The subspace
of projective space given by factoring through E/kv after base
change is equally given by the linear equation v. Here the base
changed E/kv is the quotient by spanMap, by `hf.mapQ`. -/
theorem factors {S : Type} [CommRing S] {F : Type} [AddCommGroup F] [Module S F]
    {σ : k →+* S} (f : E →ₛₗ[σ] F) (_hf : IsBC f)
    (v : E) (q : QuotientPoint S F 1) :
    (∃ g : (F ⧸ spanMap f (k ∙ v)) →ₗ[S] F ⧸ q.kernel,
      g.comp (spanMap f (k ∙ v)).mkQ = q.kernel.mkQ) ↔
    q.kernel.mkQ (f v) = 0 := by
  let K := spanMap f (k ∙ v)
  constructor
  · rintro ⟨g,e⟩
    change g.comp K.mkQ = _ at e
    have h : K.mkQ (f v) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr
        (mem_spanMap (Submodule.mem_span_singleton_self v))
    rw [← e,LinearMap.comp_apply,h,map_zero]
  · intro h
    have hk : K ≤ LinearMap.ker q.kernel.mkQ := by
      rw [show K = _ from rfl,spanMap_le,Submodule.span_singleton_le_iff_mem]
      exact h
    exact ⟨K.liftQ _ hk,rfl⟩

variable {R : Type} [CommRing R] {z : R} {π : R →+* k}
  {V : Type} [AddCommGroup V] [Module R V] {L : Submodule R V}

/-- Thus, at k-points, this is the lift condition. -/
theorem lift (M : Submodule R V) (hz : Leg z π) (h : IsModification z π 1 L M)
    (x : L) :
    h.point.kernel.mkQ (toChange π L x) = 0 ↔ (x : V) ∈ M :=
  stepQuot_eq_zero hz h.smul_mem x

/-- The single lattice in rank two. -/
theorem rankTwo (hz : Leg z π) (h : IsLattice z 2 L)
    (x : L) (hx : toChange π L x ≠ 0) (M : Submodule R V) :
    IsLattice z 2 M ∧ IsModification z π 1 L M ∧ (x : V) ∈ M ↔
      M = R ∙ (x : V) ⊔ z • L := by
  have he := h.hasRank.baseChange (isBC_toChange π L)
  have := he.finite
  let K := k ∙ (toChange π L x)
  have fk : finrank k K = 1 := finrank_span_singleton hx
  have fq : finrank k (Change π L ⧸ K) = 1 := by
    have := K.finrank_quotient_add_finrank
    rw [he.finrank,fk] at this
    omega
  let q : QuotientPoint k (Change π L) 1 :=
    ⟨K,by simpa [fq] using HasRank.of_basis (finBasis k (Change π L ⧸ K))⟩
  have hm := isModification_modify q hz
  have hx' := (mem_modify q x).mpr (Submodule.mem_span_singleton_self _)
  have e : modify q = R ∙ (x : V) ⊔ z • L := by
    refine le_antisymm ?_ (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx') ?_)
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hy
      obtain ⟨r,rfl⟩ := hz.surjective a
      obtain ⟨t,ht⟩ := (hz.change_eq_zero (y - r • x)).mp (by rw [map_sub,map_smulₛₗ,ha,sub_self])
      rw [← sub_add_cancel y (r • x), ← ht]
      exact add_mem (Submodule.mem_sup_right ⟨_,t.property,rfl⟩)
        (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨r,rfl⟩))
    · rintro _ ⟨y,hy,rfl⟩
      exact hm.smul_mem hy
  rw [← e]
  constructor
  · rintro ⟨-,hm',hx⟩
    have k : K ≤ hm'.point.kernel :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (change_mem_stepKernel hx)
    have d := hm'.point.kernel.finrank_quotient_add_finrank
    rw [hm'.point.hasRank.finrank,he.finrank] at d
    have e : q = hm'.point :=
      QuotientPoint.ext (Submodule.eq_of_le_of_finrank_eq k (fk.trans (by omega)))
    rw [e,hm'.modify_point hz]
  · rintro rfl
    exact ⟨hm.isLattice hz h,hm,hx'⟩

open Areas Incidence

/-- Intro: in rank two, degree two, vanishing at incidence. -/
theorem quadratic (k : Type) [Field k] :
    finrank k (sections1 k 1 2) = 3 ∧ finrank k (vanish k 1 2 1) = 2 :=
  loss k 1 Nat.zero_lt_one 2 1

end Hyperplane

namespace Conjugate

open scoped Pointwise
open Return Module Function
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {R k : Type} [CommRing R] [Field k]
  (p : ℕ) (π : R →+* k) (σ : R ≃+* R)

variable (R) in
abbrev Plane (p : ℕ) := Fin 2 → Localization.Away (p : R)

def rot : Localization.Away (p : R) ≃+* Localization.Away (p : R) :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (p : R))
    (T := Submonoid.powers (p : R)) _ _ σ (by simp [Submonoid.map_powers])

lemma rot_map (a : R) : rot p σ (algebraMap R _ a) = algebraMap R _ (σ a) :=
  IsLocalization.ringEquivOfRingEquiv_eq ..

def phi : Plane R p ≃ₛₗ[(σ : R →+* R)] Plane R p where
  toFun v i := rot p σ (v i)
  invFun v i := (rot p σ).symm (v i)
  left_inv _ := funext fun _ => RingEquiv.symm_apply_apply _ _
  right_inv _ := funext fun _ => RingEquiv.apply_symm_apply _ _
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' r x := funext fun i => show rot p σ (r • x i) = σ r • _ from by
    rw [Algebra.smul_def,map_mul,rot_map,Algebra.smul_def]

def boxIn : (Fin 2 → R) →ₗ[R] Plane R p :=
  LinearMap.pi fun i => (Algebra.linearMap R _).comp (LinearMap.proj i)

variable (R) in
def refLat (p : ℕ) : Submodule R (Plane R p) := LinearMap.range (boxIn p)

/-- The equation of k(1,α). -/
def test (α : k) : (Fin 2 → R) →ₛₗ[π] k where
  toFun v := π (v 1) - α * π (v 0)
  map_add' v w := by simp; ring
  map_smul' r v := by simp; ring

def lat (α : k) : Submodule R (Plane R p) :=
  (LinearMap.ker (test π α)).map (boxIn p)

lemma phi_boxIn (v : Fin 2 → R) :
    phi p σ (boxIn p v) = boxIn p (fun i => σ (v i)) :=
  funext fun _ => rot_map ..

lemma turn_ref : turn (phi p σ) (refLat R p) = refLat R p := by
  apply le_antisymm
  · rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨_, (phi_boxIn ..).symm⟩
  · rintro _ ⟨v,rfl⟩
    exact ⟨_,⟨fun i => σ.symm (v i), rfl⟩,
      (phi_boxIn ..).trans (congrArg _ (funext (fun _ => σ.apply_symm_apply _)))⟩


lemma turn_lat (τ : k →+* k) (h : ∀ r, π (σ r) = τ (π r)) (α : k) :
    turn (phi p σ) (lat p π α) = lat p π (τ α) := by
  let s := Equiv.arrowCongr (Equiv.refl (Fin 2)) σ.toEquiv
  have hv (v) : test π (τ α) (s v) = τ (test π α v) := by
    change π (σ _) - τ α * π (σ _) = τ (π (v 1) - α * _)
    rw [h,h,map_sub,map_mul]
    rfl
  apply le_antisymm
  · rintro _ ⟨_,⟨v,(h : test π α v = 0),rfl⟩,rfl⟩
    exact ⟨s v,(hv v).trans (by rw [h,map_zero]), (phi_boxIn ..).symm⟩
  · rintro _ ⟨v,h,rfl⟩
    obtain ⟨v,rfl⟩ := s.surjective v
    exact ⟨_,⟨v,τ.injective (by rw [← hv,map_zero];exact h),rfl⟩,phi_boxIn ..⟩

variable {p π} (hz : Leg (p : R) π)
include hz

lemma injBox : Injective (boxIn (R:=R) p) := by
  have h : Submonoid.powers (p : R) ≤ nonZeroDivisors R :=
    (Submonoid.powers_le).mpr (hz.regular.mem_nonZeroDivisors)
  exact fun v w e => funext (fun i => IsLocalization.injective _ h (congrFun e i))

def base : (Fin 2 → R) ≃ₗ[R] refLat R p :=
  LinearEquiv.ofInjective (boxIn p) (injBox hz)

lemma ref_lattice : IsLattice (p : R) 2 (refLat R p) where
  invertible := by
    have h : IsUnit ((p:ℕ) : Localization.Away (p : R)) := by
      simpa using IsLocalization.Away.algebraMap_isUnit
        (S:=Localization.Away (p : R)) (p : R)
    simpa only [Nat.cast_smul_eq_nsmul] using h.smul_bijective (β:=Plane R p)
  hasRank := by
    simpa using HasRank.of_basis ((Pi.basisFun R (Fin 2)).map (base hz))
  spans v := by
    obtain ⟨⟨_,n,rfl⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite
      (Submonoid.powers (p : R)) v
    choose a ha using h
    exact ⟨n,a,funext ha⟩

lemma mem_lat (α : k) (v) : boxIn p v ∈ lat p π α ↔ test π α v = 0 := by
  constructor
  · rintro ⟨u,h,e⟩
    exact (injBox hz e) ▸ h
  · exact fun h => ⟨_,h,rfl⟩

lemma step [IsLocalRing R] (α : k) :
    IsModification (p:R) π 1 (refLat R p) (lat p π α) := by
  refine (mod_iff hz).mpr ⟨by rintro _ ⟨v,-,rfl⟩; exact ⟨v,rfl⟩,?_⟩
  refine (of_surjection hz.surjective
    ((test π α).comp (base hz).symm.toLinearMap) ?_ ?_).trans (by rw [length_eq_finrank];simp)
  · change Surjective (test π α ∘ (base hz).symm)
    refine Function.Surjective.comp ?_ (base hz).symm.surjective
    intro a
    obtain ⟨r,rfl⟩ := hz.surjective a
    refine ⟨fun i => if i = 0 then 0 else r, show π r - α * π 0 = π r by simp⟩
  · intro x
    obtain ⟨v,rfl⟩ := (base hz).surjective x
    change test π α ((base hz).symm (base hz v)) = 0 ↔ boxIn p v ∈ _
    rw [LinearEquiv.symm_apply_apply,mem_lat hz]

lemma lat_injective : Injective (lat p π) := by
  intro a b e
  obtain ⟨r,rfl⟩ := hz.surjective a
  let v (i : Fin 2) : R := if i = 0 then 1 else r
  have h : boxIn p v ∈ lat p π b :=
    e ▸ (mem_lat hz _ _).mpr (show π r - π r * π 1 = 0 by simp)
  have h0 : π r - b * π 1 = 0 := (mem_lat hz _ _).mp h
  simpa [sub_eq_zero] using h0

abbrev floorLat (R : Type) [CommRing R] (p : ℕ) :=
  (p : R) • refLat R p

variable [IsLocalRing R]

lemma lower (α : k) :
    IsModification (p:R) π 1 (lat p π α) (floorLat R p) := by
  have hu := step hz α
  have hl : floorLat R p ≤ lat p π α := by
    rintro _ ⟨x,hx,rfl⟩
    exact hu.smul_mem hx
  have e := Return.add hl hu.le
  rw [((mod_iff hz).mp hu).2,shrink hz (ref_lattice hz)] at e
  refine (mod_iff hz).mpr ⟨hl,?_⟩
  exact ENat.add_left_injective_of_ne_top (n:=1) (by simp) (e.symm.trans (by norm_num))

variable (p π)

structure Diamond (α β : k) : Prop where
  leg : Leg (p:R) π
  ref_lat : IsLattice (p:R) 2 (refLat R p)
  ref_fixed : turn (phi p σ) (refLat R p) = refLat R p
  lattice (c : k) : IsLattice (p:R) 2 (lat p π c)
  upper (c : k) : IsModification (p:R) π 1 (refLat R p) (lat p π c)
  turned : turn (phi p σ) (lat p π α) = lat p π β
  distinct : lat p π β ≠ lat p π α
  infimum : lat p π α ⊓ lat p π β = floorLat R p
  criterion (M : Submodule R (Plane R p)) :
    IsLattice (p:R) 2 M ∧ IsModification (p:R) π 1 (lat p π α) M ∧
      IsModification (p:R) π 1 (lat p π β) M ↔ M = floorLat R p

lemma diamond (τ : k →+* k) (h : ∀ r, π (σ r) = τ (π r)) (α : k) (ha : τ α ≠ α) :
    Diamond p π σ α (τ α) := by
  have e := turn_lat p π σ τ h α
  have ne := (lat_injective hz).ne ha
  have hl c := (step hz c).isLattice hz (ref_lattice hz)
  have hc (M) := Return.criterion (M := M) (phi p σ) hz (ref_lattice hz) (turn_ref p σ)
    (hl α) (by rwa [e])
  simp only [e] at hc
  obtain ⟨hc₀,he⟩ := (hc _).mp ⟨(lower hz α).isLattice hz (hl α),lower hz α,lower hz _⟩
  refine ⟨hz,ref_lattice hz,turn_ref p σ,hl,step hz,e,ne,he.symm,fun M => ?_⟩
  rw [hc, and_iff_right hc₀, he]

end Conjugate

namespace Conjugate

open WittVector
variable (p : ℕ) [Fact p.Prime]

theorem witt {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    (α : k) (ha : α ∉ (⊥ : Subfield k)) :
    Diamond p constantCoeff (WittVector.frobeniusEquiv p k) α (α ^ p) := by
  refine diamond p _ _ ?_ (_root_.frobenius k p) (fun r => coeff_frobenius_charP p r 0) α
    (fun h => ha ((Subfield.mem_bot_iff_pow_eq_self k p).mpr h))
  refine ⟨.of_ne_zero (p_nonzero p k),constantCoeff_surjective p,fun a => ?_⟩
  rw [← RingHom.mem_ker, ker_constantCoeff,Ideal.mem_span_singleton]

theorem quadraticField :
    ∃ α : GaloisField p 2, α ∉ (⊥ : Subfield (GaloisField p 2)) ∧
      Diamond p constantCoeff (WittVector.frobeniusEquiv p _) α (α ^ p) := by
  suffices ∃ α : GaloisField p 2, α ∉ (⊥ : Subfield (GaloisField p 2)) by
    obtain ⟨α,h⟩ := this
    exact ⟨α,h,witt p α h⟩
  by_contra! h
  have e := FiniteField.orderOf_frobeniusAlgHom (ZMod p) (GaloisField p 2)
  have he : FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p 2) = 1 := by
    apply DFunLike.ext
    intro x
    rw [FiniteField.coe_frobeniusAlgHom,ZMod.card]
    exact (Subfield.mem_bot_iff_pow_eq_self _ p).mp (h x)
  rw [he,orderOf_one,GaloisField.finrank p (by decide)] at e
  contradiction

end Conjugate
end OAI.NumberTheory.Langlands.LatticeModifications
