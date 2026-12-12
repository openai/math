module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSimple
public import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# Direct sums in `Rep`

* finite generation for direct sums and finrank formula
* fixed spaces, admissibility
* maps from irreducible representations into direct sums
* transport along index and representation equivalences
* classification: `Rep.IsSS.isEquiv` from Hom dimensions

-/

@[expose] public section
noncomputable section

open Function

variable {R G ι : Type*}

namespace DFinsupp

variable {M : ι → Type*} [∀ i, Zero (M i)]

/-- Build a dependent finitely supported function from finite support. -/
def ofFiniteSupport (f : ∀ i, M i) (h : {i | f i ≠ 0}.Finite) : Π₀ i, M i :=
  .mk' f (Trunc.mk ⟨h.toFinset.val, fun _ =>
    or_iff_not_imp_right.mpr fun hi => h.mem_toFinset.mpr hi⟩)

@[simp] theorem ofFiniteSupport_apply (f : ∀ i, M i) (h) (i : ι) :
    ofFiniteSupport f h i = f i := rfl

end DFinsupp

namespace DirectSum
section

variable (R) [Semiring R] (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

def restrictEquiv (s : Set ι) (h : ∀ i ∉ s, Subsingleton (M i)) :
    (⨁ i, M i) ≃ₗ[R] (⨁ i : s, M i) := by
  classical
  refine .ofBijective (DFinsupp.subtypeDomainLinearMap R M (· ∈ s)) ⟨?_, ?_⟩
  · intro x y e
    refine DFinsupp.ext fun i => ?_
    by_cases hi : i ∈ s
    · exact congrArg (· ⟨i, hi⟩) e
    · exact (h i hi).elim _ _
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a + b, map_add ..⟩
    | of i x =>
      refine ⟨of M i x, DFinsupp.ext fun j => ?_⟩
      change (of M i x) j = _
      by_cases hj : j = i
      · subst j
        rw [of_eq_same, of_eq_same]
      · rw [of_eq_of_ne _ _ _ (mt Subtype.ext hj), of_eq_of_ne _ _ _ hj]

@[simp] theorem restrictEquiv_apply (s : Set ι) (h) (x : ⨁ i, M i) (j : s) :
    restrictEquiv R M s h x j = x j := rfl

theorem finite_support_of_fg (U : Submodule R (⨁ i, M i)) (hU : U.FG) :
    {i | ∃ x ∈ U, x i ≠ 0}.Finite := by
  obtain ⟨s, rfl⟩ := hU
  refine (s.finite_toSet.biUnion (fun x _ => DFinsupp.finite_support x)).subset ?_
  rintro i ⟨x, hx, h⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  by_contra! H
  exact h (LinearMap.eqOn_span (f := component R ι M i) (g := 0) (fun y => H y) hx)

theorem module_finite_iff : Module.Finite R (⨁ i, M i) ↔
    (∀ i, Module.Finite R (M i)) ∧ {i | Nontrivial (M i)}.Finite := by
  classical
  constructor
  · intro _
    refine ⟨fun i => Module.Finite.of_surjective (component R ι M i)
      (fun x => ⟨of M i x, of_eq_same (β := M) i x⟩), ?_⟩
    refine (finite_support_of_fg R M _ Module.Finite.fg_top).subset ?_
    intro i (_ : Nontrivial (M i))
    obtain ⟨x, hx⟩ := exists_ne (0 : M i)
    exact ⟨of M i x, Submodule.mem_top, by rw [of_eq_same]; exact hx⟩
  · rintro ⟨h, hs⟩
    have := hs.to_subtype
    exact Module.Finite.equiv (restrictEquiv R M {i | Nontrivial (M i)}
      (fun _ hi => not_nontrivial_iff_subsingleton.mp hi)).symm

end

theorem finrank_eq_finsum (R : Type*) [Semiring R] [StrongRankCondition R] (M : ι → Type*)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
    [Module.Finite R (⨁ i, M i)] :
    Module.finrank R (⨁ i, M i) = ∑ᶠ i, Module.finrank R (M i) := by
  obtain ⟨h, hs⟩ := (module_finite_iff R M).mp inferInstance
  let := hs.fintype
  rw [(restrictEquiv R M {i | Nontrivial (M i)}
      (fun _ hi => not_nontrivial_iff_subsingleton.mp hi)).finrank_eq, Module.finrank_directSum,
    finsum_eq_sum_of_support_subset _ (s := hs.toFinset),
    Finset.sum_subtype _ (fun _ => hs.mem_toFinset)]
  rw [hs.coe_toFinset]
  have := nontrivial_of_invariantBasisNumber R
  exact fun _ hi => Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hi)

end DirectSum

open DirectSum

namespace Rep

variable [Group G]

section

variable [CommRing R] (P : ι → Rep R G)

/-! ## Fixed spaces -/

theorem mem_Fixed_dsum (K : Subgroup G) (x : dsum P) :
    x ∈ (dsum P).Fixed K ↔ ∀ i, dsumProj P i x ∈ (P i).Fixed K :=
  ⟨fun hx i => (dsumProj P i).mem_Fixed hx, fun h =>
    (dsum P).mem_Fixed.mpr fun g hg => dsum_ext _ fun i =>
      ((dsumProj P i).map_ρ g x).trans ((P i).mem_Fixed.mp (h i) g hg)⟩

def fixedDSum (K : Subgroup G) :
    (dsum P).Fixed K ≃ₗ[R] ⨁ i, (P i).Fixed K where
  toFun x := DFinsupp.mk' (fun i => (dsumProj P i).fixed K x)
    (x.val.support'.map fun s => ⟨s.val, fun i => (s.2 i).imp_right Subtype.ext⟩)
  invFun y := ⟨DFinsupp.mk' (fun i => (y i).val) (y.support'.map fun s =>
    ⟨s.val, fun i => (s.2 i).imp_right (congrArg Subtype.val)⟩),
    (mem_Fixed_dsum P K _).mpr fun i => (y i).2⟩
  left_inv _ := Subtype.ext (DFinsupp.ext fun _ => rfl)
  right_inv _ := DFinsupp.ext fun _ => rfl
  map_add' _ _ := DFinsupp.ext fun _ => rfl
  map_smul' _ _ := DFinsupp.ext fun _ => rfl

theorem fixedDSum_apply (K : Subgroup G) (x) (i : ι) :
    fixedDSum P K x i = (dsumProj P i).fixed K x := rfl

theorem finite_fixed_dsum_iff (K : Subgroup G) :
    Module.Finite R ((dsum P).Fixed K) ↔
      (∀ i, Module.Finite R ((P i).Fixed K)) ∧ {i | (P i).Fixed K ≠ ⊥}.Finite := by
  rw [Module.Finite.equiv_iff (fixedDSum P K), DirectSum.module_finite_iff]
  simp only [Submodule.nontrivial_iff_ne_bot]

variable {P} [TopologicalSpace G]

theorem IsAdm.finite_dsum_support (hp : (dsum P).IsAdm) {K : Subgroup G}
    (hK : IsOpen (K : Set G)) :
    {i | (P i).Fixed K ≠ ⊥}.Finite :=
  ((finite_fixed_dsum_iff P K).mp (hp.finite K hK)).2

theorem IsAdm.of_dsum (hp : (dsum P).IsAdm) (i : ι) : (P i).IsAdm :=
  ⟨hp.smooth.of_surjective _ (dsumProj_surjective _ i),
    fun K hK => ((finite_fixed_dsum_iff P K).mp (hp.finite K hK)).1 i⟩

theorem IsAdm.dsum (hp : ∀ i, (P i).IsAdm)
    (h : ∀ K : Subgroup G, IsOpen (K : Set G) → {i | (P i).Fixed K ≠ ⊥}.Finite) :
    (dsum P).IsAdm :=
  ⟨.dsum fun i => (hp i).smooth,
    fun K hK => (finite_fixed_dsum_iff P K).mpr ⟨fun i => (hp i).finite K hK, h K hK⟩⟩

theorem IsAdm.dsum_finite [Finite ι] (hp : ∀ i, (P i).IsAdm) : (Rep.dsum P).IsAdm :=
  .dsum hp fun _ _ => Set.toFinite _

end

theorem IsAdm.finrank_fixed_dsum [Field R] [TopologicalSpace G] {P : ι → Rep R G}
    (hp : (Rep.dsum P).IsAdm) {K : Subgroup G} (hK : IsOpen (K : Set G)) :
    Module.finrank R ((Rep.dsum P).Fixed K) = ∑ᶠ i, Module.finrank R ((P i).Fixed K) := by
  have := hp.finite K hK
  have := Module.Finite.equiv (fixedDSum P K)
  rw [(fixedDSum P K).finrank_eq, DirectSum.finrank_eq_finsum]

/-! ## Equivalences -/

section

variable [CommRing R] (P : ι → Rep R G) {κ : Type*} (Q : ι → Rep R G)

theorem injective_dsumMap (f : ∀ i, (P i).Hom' (Q i))
    (h : ∀ i, Injective (f i)) : Injective (dsumMap P Q f) := by
  intro x y e
  refine dsum_ext _ fun i => h i ?_
  rw [← dsumProj_Map, ← dsumProj_Map, e]

theorem surjective_dsumMap (f : ∀ i, (P i).Hom' (Q i))
    (h : ∀ i, Surjective (f i)) : Surjective (dsumMap P Q f) := by
  classical
  intro x
  induction x using dsum_induction with
  | zero => exact ⟨0, map_zero _⟩
  | single i x =>
    obtain ⟨y, rfl⟩ := h i x
    exact ⟨_, dsumMap_In P Q f i y⟩
  | add x y hx hy =>
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, rfl⟩ := hy
    exact ⟨_, map_add ..⟩

def dsumEquiv (e : ∀ i, (P i).Equiv' (Q i)) :
    (dsum P).Equiv' (dsum Q) :=
  (dsumMap P Q fun i => (e i).hom').ofBijective'
    ⟨injective_dsumMap _ _ _ fun i => (e i).injective,
      surjective_dsumMap _ _ _ fun i => (e i).surjective⟩

theorem dsumEquiv_apply (e : ∀ i, (P i).Equiv' (Q i)) (x : dsum P) (i : ι) :
    dsumEquiv P Q e x i = e i (x i) :=
  dsumMap_apply P Q (fun i => (e i).hom') x i

@[simp] theorem dsumEquiv_In [DecidableEq ι] (e : ∀ i, (P i).Equiv' (Q i))
    (i : ι) (x : P i) :
    dsumEquiv P Q e (dsumIn P i x) = dsumIn Q i (e i x) :=
  dsumMap_In P Q (fun i => (e i).hom') i x

def dsumReindex (e : κ ≃ ι) :
    (dsum P).Equiv' (dsum fun i => P (e i)) :=
  equiv _ _ (lequivCongrLeft R (M := fun i => P i) e.symm) fun g x => by
    refine DFinsupp.ext fun i => ?_
    rw [dsum_ρ_apply]
    exact dsum_ρ_apply P g x (e i)

theorem dsumReindex_apply (e : κ ≃ ι) (x : dsum P) (i : κ) :
    dsumReindex P e x i = x (e i) :=
  lequivCongrLeft_apply R e.symm x i

@[simp] theorem dsumReindex_In [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι)
    (i : κ) (x : P (e i)) :
    dsumReindex P e (dsumIn P (e i) x) = dsumIn (fun j => P (e j)) i x := by
  exact lequivCongrLeft_lof R (M := fun j => P j) (e := e.symm) (k := i) rfl x x rfl

theorem IsEquiv.dsum {P : ι → Rep R G} {Q : ι → Rep R G}
    (e : ∀ i, (P i).IsEquiv (Q i)) : (dsum P).IsEquiv (dsum Q) :=
  ⟨dsumEquiv _ _ fun i => (e i).equiv⟩

theorem isEquiv_dsum {P : ι → Rep R G} {Q : κ → Rep R G}
    (e : ι ≃ κ) (h : ∀ i, (P i).IsEquiv (Q (e i))) :
    (dsum P).IsEquiv (dsum Q) :=
  (IsEquiv.dsum h).trans (dsumReindex Q e).isEquiv.symm

def dsumPull {H : Type*} [Group H] (f : H →* G) :
    ((dsum P).pull f).Equiv' (dsum fun i => (P i).pull f) :=
  Equiv'.refl' _

def dsumTwist (χ : G →* R) :
    ((dsum P).twist χ).Equiv' (dsum fun i => (P i).twist χ) :=
  equiv _ _ (LinearEquiv.refl R (dsum P)) fun g x => by
    change χ g • (dsum P).ρ g x = _
    refine DFinsupp.ext fun i => ?_
    exact (congrArg (χ g • ·) (dsum_ρ_apply P g x i)).trans
      (dsum_ρ_apply (fun i => (P i).twist χ) g x i).symm

theorem dsumPull_apply {H : Type*} [Group H] (f : H →* G) (x) :
    dsumPull P f x = x := rfl

theorem dsumTwist_apply (χ : G →* R) (x) : dsumTwist P χ x = x := rfl

end

/-! ## Hom and direct sums -/

section

variable [CommRing R] (P : ι → Rep R G) (π : Rep R G)

def dsumHomOut [DecidableEq ι] : (dsum P).Hom' π ≃ₗ[R] (∀ i, (P i).Hom' π) where
  toFun f i := f.comp' (dsumIn P i)
  invFun := dsumLift P
  left_inv f := by
    refine DFunLike.ext _ _ fun x => ?_
    induction x using dsum_induction with
    | zero => rw [map_zero, map_zero]
    | single i x => rw [dsumLift_In]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv f := funext fun i => DFunLike.ext _ _ (dsumLift_In P f i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dsumHomOut_apply [DecidableEq ι] (f : (dsum P).Hom' π) (i : ι) :
    dsumHomOut P π f i = f.comp' (dsumIn P i) := rfl

theorem dsumHomOut_symm_apply [DecidableEq ι] (f : ∀ i, (P i).Hom' π) :
    (dsumHomOut P π).symm f = dsumLift P f := rfl

def toDSum (f : ∀ i, π.Hom' (P i)) (h : ∀ x, {i | f i x ≠ 0}.Finite) :
    π.Hom' (dsum P) :=
  hom _ _
    { toFun := fun x => DFinsupp.ofFiniteSupport _ (h x)
      map_add' x y := DFinsupp.ext fun i => map_add (f i) x y
      map_smul' c x := DFinsupp.ext fun i => map_smul (f i) c x }
    fun g x => DFinsupp.ext fun i => by rw [dsum_ρ_apply]; exact (f i).map_ρ g x

theorem toDSum_apply (f : ∀ i, π.Hom' (P i)) (h) (x) (i) :
    toDSum P π f h x i = f i x := rfl

def dsumHomIn : (⨁ i, π.Hom' (P i)) →ₗ[R] π.Hom' (dsum P) where
  toFun f := toDSum P π f (fun x => (DFinsupp.finite_support f).subset fun i hi e =>
    hi ((f i).eq_zero_iff.mp e x))
  map_add' _ _ := DFunLike.ext _ _ fun _ => DFinsupp.ext fun _ => rfl
  map_smul' _ _ := DFunLike.ext _ _ fun _ => DFinsupp.ext fun _ => rfl

theorem dsumHomIn_apply (f : ⨁ i, π.Hom' (P i)) (x) (i) :
    dsumHomIn P π f x i = f i x := rfl

theorem injective_dsumHomIn : Injective (dsumHomIn P π) :=
  fun _ _ e => DFinsupp.ext fun i => DFunLike.ext _ _ fun x =>
    congrArg (dsumProj P i) (DFunLike.congr_fun e x)

theorem dsumHomIn_of [DecidableEq ι] (i : ι) (f : π.Hom' (P i)) :
    dsumHomIn P π (DirectSum.of _ i f) = (dsumIn P i).comp' f := by
  refine DFunLike.ext _ _ fun x => DFinsupp.ext fun j => ?_
  change DirectSum.of (fun i => π.Hom' (P i)) i f j x = dsumProj P j (dsumIn P i (f x))
  by_cases h : j = i
  · subst j; rw [of_eq_same, dsumProj_In]
  · rw [of_eq_of_ne _ _ _ h, dsumProj_In_of_ne _ h]
    rfl

def homDSumEquiv (h : ∀ f : π.Hom' (dsum P),
    {i | (dsumProj P i).comp' f ≠ 0}.Finite) :
    π.Hom' (dsum P) ≃ₗ[R] ⨁ i, π.Hom' (P i) where
  toFun f := DFinsupp.ofFiniteSupport _ (h f)
  invFun := dsumHomIn P π
  left_inv _ := DFunLike.ext _ _ fun _ => DFinsupp.ext fun _ => rfl
  right_inv _ := DFinsupp.ext fun _ => DFunLike.ext _ _ fun _ => rfl
  map_add' _ _ := DFinsupp.ext fun _ => DFunLike.ext _ _ fun _ => rfl
  map_smul' _ _ := DFinsupp.ext fun _ => DFunLike.ext _ _ fun _ => rfl

theorem homDSumEquiv_apply (h) (f : π.Hom' (dsum P)) (i : ι) :
    homDSumEquiv P π h f i = (dsumProj P i).comp' f := rfl

theorem homDSumEquiv_symm (h) :
    (homDSumEquiv P π h).symm.toLinearMap = dsumHomIn P π := rfl

theorem finite_supp_of_finite [Module.Finite R π] (f : π.Hom' (dsum P)) :
    {i | (dsumProj P i).comp' f ≠ 0}.Finite := by
  refine (finite_support_of_fg R (fun i => P i) _
    (Submodule.fg_range f.toLinearMap)).subset ?_
  intro i hi
  obtain ⟨x, hx⟩ := ((dsumProj P i).comp' f).exists_ne_zero hi
  exact ⟨_, ⟨x, rfl⟩, hx⟩

end

variable [Field R] {π : Rep R G} {σ : Rep R G} {P : ι → Rep R G}

namespace IsIrred

variable (hp : π.IsIrred)
include hp

theorem finite_supp (f : π.Hom' (dsum P)) :
    {i | (dsumProj P i).comp' f ≠ 0}.Finite := by
  have := hp.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : π)
  exact (DFinsupp.finite_support (f x)).subset fun _ h e => h (hp.hom_ext hx e)

abbrev homDSum (P : ι → Rep R G) :
    π.Hom' (dsum P) ≃ₗ[R] ⨁ i, π.Hom' (P i) :=
  homDSumEquiv P π hp.finite_supp

theorem homDSum_apply (f : π.Hom' (dsum P)) (i) :
    hp.homDSum P f i = (dsumProj P i).comp' f := rfl

theorem homDSum_symm_of [DecidableEq ι] (i : ι) (f : π.Hom' (P i)) :
    (hp.homDSum P).symm (DirectSum.of _ i f) = (dsumIn P i).comp' f :=
  dsumHomIn_of ..

theorem finrank_hom_dsum [Module.Finite R (π.Hom' (dsum P))] :
    Module.finrank R (π.Hom' (dsum P)) = ∑ᶠ i, Module.finrank R (π.Hom' (P i)) := by
  have := Module.Finite.equiv (hp.homDSum P)
  rw [(hp.homDSum P).finrank_eq, DirectSum.finrank_eq_finsum]

theorem finite_hom_dsum_support [Module.Finite R (π.Hom' (dsum P))] :
    {i | Nontrivial (π.Hom' (P i))}.Finite :=
  ((DirectSum.module_finite_iff _ _).mp (Module.Finite.equiv (hp.homDSum P))).2

theorem exists_isEquiv (h : ∀ i, (P i).IsIrred)
    {f : π.Hom' (dsum P)} (hf : f ≠ 0) : ∃ i, π.IsEquiv (P i) := by
  by_contra! H
  apply hf
  refine DFunLike.ext _ _ fun x => dsum_ext _ fun i => ?_
  exact DFunLike.congr_fun (hp.eq_zero (h i) (H i) ((dsumProj P i).comp' f)) x

theorem finite_dsum_equiv [Module.Finite R (π.Hom' (dsum P))] :
    {i | π.IsEquiv (P i)}.Finite :=
  hp.finite_hom_dsum_support.subset fun _ (e : π.IsEquiv _) =>
    (hp.nontrivial_hom_iff (hp.of_isEquiv e)).mpr e

theorem finrank_hom_dsum_eq [Module.Finite R (π.Hom' (dsum P))]
    (h : ∀ i, (P i).IsIrred) :
    Module.finrank R (π.Hom' (dsum P)) =
      {i | π.IsEquiv (P i)}.ncard * Module.finrank R (π.Hom' π) := by
  have hs := hp.finite_dsum_equiv (P := P)
  rw [hp.finrank_hom_dsum, Set.ncard_eq_toFinset_card _ hs,
    finsum_eq_sum_of_support_subset _ (s := hs.toFinset)]
  · rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨e⟩ := hs.mem_toFinset.mp hi
    exact (e.postHom π).finrank_eq.symm
  · rw [hs.coe_toFinset]
    exact fun i hi => (hp.nontrivial_hom_iff (h i)).mp
      (Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hi))

end IsIrred

theorem IsEquiv.finrank_hom (e : π.IsEquiv σ) (τ : Rep R G) :
    Module.finrank R (τ.Hom' π) = Module.finrank R (τ.Hom' σ) :=
  (e.equiv.postHom τ).finrank_eq

variable [TopologicalSpace G]

theorem IsAI.finrank_hom_dsum_eq [IsAlgClosed R] [IsTopologicalGroup G]
    (hp : π.IsAI) (ha : (dsum P).IsAdm) (h : ∀ i, (P i).IsIrred) :
    Module.finrank R (π.Hom' (dsum P)) = {i | π.IsEquiv (P i)}.ncard := by
  have := ha.finite_hom hp.irred
  rw [hp.irred.finrank_hom_dsum_eq h, hp.finrank_end, mul_one]

universe u

theorem IsSS.decompose_ai {π : Rep.{u} R G} (hp : π.IsSS) (ha : π.IsAdm) :
    ∃ (ι : Type u) (P : ι → Rep.{u} R G),
      (∀ i, (P i).IsAI) ∧ π.IsEquiv (Rep.dsum P) := by
  obtain ⟨ι, P, h, e⟩ := hp.decompose
  exact ⟨ι, P, fun i => ⟨(ha.of_isEquiv e).of_dsum i, h i⟩, e⟩

variable [IsTopologicalGroup G]

/-- Match irreducible summands, using finiteness of each multiplicity. -/
theorem exists_index_equiv {P : ι → Rep.{u} R G} {κ : Type*} {Q : κ → Rep.{u} R G}
    (hp : ∀ i, (P i).IsIrred) (hpa : (dsum P).IsAdm)
    (hq : ∀ i, (Q i).IsIrred) (hqa : (dsum Q).IsAdm)
    (h : ∀ τ : Rep.{u} R G, τ.IsAI →
      Module.finrank R (τ.Hom' (dsum P)) = Module.finrank R (τ.Hom' (dsum Q))) :
    ∃ e : ι ≃ κ, ∀ i, (P i).IsEquiv (Q (e i)) := by
  have hm (τ : Rep.{u} R G) (ht : τ.IsAI) :
      Nonempty (↥{i | τ.IsEquiv (P i)} ≃ ↥{i | τ.IsEquiv (Q i)}) := by
    have := hpa.finite_hom ht.irred
    have := hqa.finite_hom ht.irred
    have := (ht.irred.finite_dsum_equiv (P := P)).to_subtype
    have := (ht.irred.finite_dsum_equiv (P := Q)).to_subtype
    have he := (ht.finrank_hom_pos ht.adm).mpr
      ((ht.irred.nontrivial_hom_iff ht.irred).mpr (.refl τ))
    rw [← Finite.card_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      ← Nat.mul_right_cancel_iff he, ← ht.irred.finrank_hom_dsum_eq hp,
      ← ht.irred.finrank_hom_dsum_eq hq]
    exact h τ ht
  let S := {τ : Rep.{u} R G // τ.IsAI}
  let r : Setoid S :=
    ⟨fun p q => p.val.IsEquiv q.val, fun _ => .refl _, fun e => e.symm, fun e f => e.trans f⟩
  let p (i : ι) := Quotient.mk r ⟨P i, hpa.of_dsum i, hp i⟩
  let q (i : κ) := Quotient.mk r ⟨Q i, hqa.of_dsum i, hq i⟩
  have hex (s : Quotient r) : Nonempty ({i // p i = s} ≃ {i // q i = s}) := by
    induction s using Quotient.inductionOn with
    | _ τ =>
      obtain ⟨e⟩ := hm τ.val τ.property
      exact ⟨(Equiv.subtypeEquivRight (fun _ => eq_comm.trans Quotient.eq)).trans
        (e.trans (Equiv.subtypeEquivRight fun _ => by symm; exact eq_comm.trans Quotient.eq))⟩
  let e s := (hex s).some
  exact ⟨Equiv.ofFiberEquiv e, fun i => Quotient.eq.mp (Equiv.ofFiberEquiv_map e i).symm⟩

/-- Admissible semisimple representations are determined by multiplicities. -/
theorem IsSS.isEquiv {π σ : Rep.{u} R G}
    (hp : π.IsSS) (hpa : π.IsAdm)
    (hs : σ.IsSS) (hsa : σ.IsAdm)
    (h : ∀ τ : Rep.{u} R G, τ.IsAI →
      Module.finrank R (τ.Hom' π) = Module.finrank R (τ.Hom' σ)) :
    π.IsEquiv σ := by
  obtain ⟨_, _, hp', ep⟩ := hp.decompose
  obtain ⟨_, _, hs', es⟩ := hs.decompose
  obtain ⟨e, he⟩ := exists_index_equiv hp' (hpa.of_isEquiv ep) hs' (hsa.of_isEquiv es)
    (fun τ ht => by rw [← ep.finrank_hom, ← es.finrank_hom]; exact h τ ht)
  exact ep.trans ((isEquiv_dsum e he).trans es.symm)

end Rep
