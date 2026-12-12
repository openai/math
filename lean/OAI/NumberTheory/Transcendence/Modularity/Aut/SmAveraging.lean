module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.GroupTheory.Index

/-! # Averaging over groups with finite orbits

Algebraic sum/averaging tool, including where coefficients are torsion. We
use the canonical map from invariants to coinvariants; if bijective
we have a canonical averaging projector. This applies when every vector
is fixed by some normal subgroup of finite index invertible in the ring,
and gives the coset sum formula.

* `Representation.avgEnd`, with spec under `Representation.HasAvg`.

-/

@[expose] public section
noncomputable section


namespace Representation

variable {R G V W : Type*} [CommRing R] [Group G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

open Coinvariants

/-- The canonical map from invariants to coinvariants is bijective. -/
def HasAvg (ρ : Representation R G V) : Prop :=
  Function.Bijective (mk ρ ∘ₗ ρ.invariants.subtype)

/-- The resulting equivalence. -/
def HasAvg.equiv {ρ : Representation R G V} (h : ρ.HasAvg) :
    ρ.invariants ≃ₗ[R] Coinvariants ρ :=
  LinearEquiv.ofBijective _ h

open Classical in
/-- The averaging projector. Zero in the absence of `HasAvg`. -/
def avgEnd (ρ : Representation R G V) : Module.End R V :=
  if h : ρ.HasAvg then ρ.invariants.subtype ∘ₗ h.equiv.symm ∘ₗ mk ρ else 0

namespace HasAvg

variable {ρ : Representation R G V} (h : ρ.HasAvg)
include h

lemma avgEnd_apply (v : V) :
    ρ.avgEnd v = h.equiv.symm (mk ρ v) := by
  rw [avgEnd, dite_eq_left h]; rfl

lemma self_avgEnd (g : G) (v : V) :
    ρ g (ρ.avgEnd v) = ρ.avgEnd v := by
  rw [h.avgEnd_apply]
  exact (h.equiv.symm _).property g

lemma avgEnd_self (g : G) (v : V) :
    ρ.avgEnd (ρ g v) = ρ.avgEnd v := by
  simp only [h.avgEnd_apply, mk_self_apply]

lemma mk_avgEnd (v : V) : mk ρ (ρ.avgEnd v) = mk ρ v := by
  rw [h.avgEnd_apply]
  exact h.equiv.apply_symm_apply _

lemma avgEnd_eq {v w : V} (h1 : ∀ g, ρ g w = w)
    (h2 : mk ρ w = mk ρ v) : ρ.avgEnd v = w := by
  rw [h.avgEnd_apply, ← h2]
  exact congrArg Subtype.val (h.equiv.symm_apply_apply ⟨w,h1⟩)

lemma avgEnd_of_mem (v : V) (hv : ∀ g, ρ g v = v) : ρ.avgEnd v = v :=
  h.avgEnd_eq hv rfl

lemma avgEnd_avgEnd (v : V) : ρ.avgEnd (ρ.avgEnd v) = ρ.avgEnd v :=
  h.avgEnd_of_mem _ (fun g => h.self_avgEnd g v)

lemma apply_avgEnd (f : V →ₗ[R] W) (hf : ∀ g v, f (ρ g v) = f v)
    (v : V) : f (ρ.avgEnd v) = f v :=
  congrArg (lift ρ f (fun g => LinearMap.ext (hf g))) (h.mk_avgEnd v)

lemma map {ρ' : Representation R G W} (h' : ρ'.HasAvg)
    (f : V →ₗ[R] W) (hf : ∀ g v, f (ρ g v) = ρ' g (f v)) (v : V) :
    f (ρ.avgEnd v) = ρ'.avgEnd (f v) := by
  symm
  apply h'.avgEnd_eq
  · intro g; rw [← hf, h.self_avgEnd]
  · refine h.apply_avgEnd (mk ρ' ∘ₗ f) (fun g w => ?_) v
    simp only [LinearMap.comp_apply, hf, mk_self_apply]

end HasAvg

variable {ρ : Representation R G V}

lemma apply_eq_of_coset (K : Subgroup G) {v : V} (hv : ∀ g ∈ K, ρ g v = v) {a b : G}
    (e : (a : G ⧸ K) = b) : ρ a v = ρ b v := by
  simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] using
    congrArg (ρ a) (hv _ (QuotientGroup.eq.mp e)).symm

lemma coset_sum_invariant (K : Subgroup G) [Fintype (G ⧸ K)]
    {v : V} (hv : ∀ g ∈ K, ρ g v = v) :
    (∑ x : G ⧸ K, ρ x.out v) ∈ ρ.invariants := by
  intro g
  rw [map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun x => ?_)
  rw [← Module.End.mul_apply, ← map_mul]
  apply apply_eq_of_coset K hv
  exact (congrArg (fun z : G ⧸ K => g • z) x.out_eq).trans (g • x).out_eq.symm

lemma mk_coset_sum (ρ : Representation R G V) (K : Subgroup G)
    [Fintype (G ⧸ K)] (v : V) :
    mk ρ (∑ x : G ⧸ K, ρ x.out v) = K.index • mk ρ v := by
  simp [K.index_eq_card, Nat.card_eq_fintype_card]

lemma HasAvg.sum_eq (h : ρ.HasAvg) (K : Subgroup G) [Fintype (G ⧸ K)]
    {v : V} (hv : ∀ g ∈ K, ρ g v = v) :
    (∑ x : G ⧸ K, ρ x.out v) = K.index • ρ.avgEnd v := by
  rw [← map_nsmul]
  exact (h.avgEnd_eq (coset_sum_invariant K hv) (by rw [mk_coset_sum, map_nsmul])).symm

lemma HasAvg.sum_eq_of_bijective (h : ρ.HasAvg) (K : Subgroup G)
    {ι : Type*} [Fintype ι] (f : ι → G)
    (hf : Function.Bijective (fun i => (f i : G ⧸ K)))
    {v : V} (hv : ∀ g ∈ K, ρ g v = v) :
    (∑ i, ρ (f i) v) = K.index • ρ.avgEnd v := by
  let e := Equiv.ofBijective _ hf
  let := Fintype.ofEquiv ι e
  rw [← h.sum_eq K hv]
  exact Fintype.sum_equiv e _ _ (fun i => apply_eq_of_coset K hv (e i).out_eq.symm)

lemma coset_sum_self_apply (K : Subgroup G) [Fintype (G ⧸ K)] [K.Normal]
    {v : V} (hv : ∀ g ∈ K, ρ g v = v) (g : G) :
    (∑ x : G ⧸ K, ρ x.out (ρ g v)) = ∑ x : G ⧸ K, ρ x.out v := by
  refine Fintype.sum_equiv (Equiv.mulRight (g : G ⧸ K)) _ _ (fun x => ?_)
  rw [← Module.End.mul_apply, ← map_mul]
  apply apply_eq_of_coset K hv
  rw [QuotientGroup.mk_mul]
  exact (congrArg (· * (g : G ⧸ K)) x.out_eq).trans (x * (g : G ⧸ K)).out_eq.symm

private lemma sum_zero_of_kernel
    (h : ∀ v : V, ∃ U : Subgroup G, U.Normal ∧ U.index ≠ 0 ∧ IsUnit (U.index : R) ∧
      ∀ g ∈ U, ρ g v = v)
    (v : V) (hv : v ∈ Coinvariants.ker ρ) :
    ∃ U : Subgroup G, U.Normal ∧ U.index ≠ 0 ∧ IsUnit (U.index : R) ∧
      ∀ K : Subgroup G, K ≤ U → ∀ [K.Normal] [Fintype (G ⧸ K)],
        (∑ x : G ⧸ K, ρ x.out v) = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨g,w⟩,rfl⟩ := hv
    obtain ⟨U, n, f, u, hw⟩ := h w
    refine ⟨U, n, f, u, fun K hK _ _ => ?_⟩
    simp only [map_sub, Finset.sum_sub_distrib]
    rw [coset_sum_self_apply K (fun _ a => hw _ (hK a)), sub_self]
  | zero =>
    obtain ⟨U,n,f,u,_⟩ := h 0
    exact ⟨U,n,f,u, by simp⟩
  | smul a v _ ih =>
    obtain ⟨U,n,f,u,m⟩ := ih
    exact ⟨U,n,f,u, fun K hK _ _ => by simp [← Finset.smul_sum, m _ hK]⟩
  | add x y _ _ ix iy =>
    obtain ⟨U,nx,fx,ux,mx⟩ := ix
    obtain ⟨W,ny,fy,uy,my⟩ := iy
    refine ⟨U ⊓ W, inferInstance, Subgroup.index_inf_ne_zero fx fy, ?_, ?_⟩
    · rw [← Subgroup.relIndex_mul_index inf_le_right, Subgroup.inf_relIndex_right,
        Nat.cast_mul]
      exact (isUnit_of_dvd_unit (Nat.cast_dvd_cast (U.relIndex_dvd_index_of_normal W)) ux).mul uy
    · intro K hK _ _
      simp only [map_add, Finset.sum_add_distrib]
      rw [mx _ (le_trans hK inf_le_left), my _ (le_trans hK inf_le_right), add_zero]

/-- Averaging applies if every vector is fixed by a normal subgroup
of finite index, invertible in the coefficient ring. -/
lemma hasAvg_of_finite (ρ : Representation R G V)
    (h : ∀ v : V, ∃ U : Subgroup G, U.Normal ∧ U.index ≠ 0 ∧ IsUnit (U.index : R) ∧
      ∀ g ∈ U, ρ g v = v) :
    ρ.HasAvg := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ e
    obtain ⟨U,n,f,u,m⟩ := sum_zero_of_kernel h v ((mk_eq_zero _).mp e)
    let := Subgroup.fintypeOfIndexNeZero f
    rw [mem_invariants] at hv
    exact Subtype.ext <| u.smul_left_cancel.mp (show (U.index : R) • v = (U.index : R) • 0 from by
      simpa [Nat.cast_smul_eq_nsmul, hv, U.index_eq_card, Nat.card_eq_fintype_card] using m _ le_rfl)
  · intro x
    obtain ⟨v,rfl⟩ := mk_surjective _ x
    obtain ⟨U,-,f,u,hv⟩ := h v
    let := Subgroup.fintypeOfIndexNeZero f
    obtain ⟨w,hw⟩ := u.smul_bijective.2 (⟨_,coset_sum_invariant U hv⟩ : ρ.invariants)
    change (U.index : R) • w = _ at hw
    exact ⟨w, u.smul_left_cancel.mp (by
      rw [← map_smul, hw, Nat.cast_smul_eq_nsmul]
      exact mk_coset_sum ..)⟩

lemma hasAvg_finite_group [Finite G] (ρ : Representation R G V)
    (h : IsUnit (Nat.card G : R)) : ρ.HasAvg :=
  ρ.hasAvg_of_finite fun _ => ⟨⊥, inferInstance,
    Subgroup.index_ne_zero_of_finite, by simpa, by simp⟩

lemma avgEnd_eq_averageMap [Fintype G] [Invertible (Fintype.card G : R)]
    (ρ : Representation R G V) : ρ.avgEnd = ρ.averageMap := by
  have h := ρ.hasAvg_finite_group (by
    rw [Nat.card_eq_fintype_card]; exact isUnit_of_invertible _)
  ext v
  apply h.avgEnd_eq (ρ.averageMap_invariant v)
  simp [averageMap, GroupAlgebra.average, ← Nat.cast_smul_eq_nsmul R, smul_smul]

end Representation
