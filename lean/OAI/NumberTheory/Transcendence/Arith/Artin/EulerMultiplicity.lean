module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Rank
public import OAI.NumberTheory.Transcendence.Arith.Artin.EulerPolynomial
public import OAI.NumberTheory.Transcendence.Arith.Artin.EulerTwist

/-!
# Euler multiplicity by local rank of twist

Given finite place v, take a Galois character unramified at v with
value z on arithmetic Frobenius. The multiplicity of z in the
Euler polynomial equals the local rank of the representation
twisted by this character. Also deduce independence of Frobenius choices.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Polynomial Representation
namespace Artin
open Arith Local

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Artin qbar G) (χ : CFT.Char G)

@[implicit_reducible]
def twist : Artin qbar G where
  V := A.V
  ρ := {
    toFun g := χ g • A.ρ g
    map_one' := by rw [map_one,map_one,one_smul]
    map_mul' g t := by rw [map_mul,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul] }
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds
    filter_upwards [χ.isOpen_ker.mem_nhds χ.ker.one_mem, A.isOpen_ker.mem_nhds A.ρ.ker.one_mem]
      with g hg hg'
    change χ g • A.ρ g = 1
    rw [show χ g = 1 from hg, one_smul]; exact hg'

theorem character_twist :
    (A.twist χ).character = A.character * χ := by
  funext g
  rw [Pi.mul_apply,mul_comm,character_apply,character_apply]
  exact (LinearMap.trace qbar _).map_smul _ _

theorem character_twist_tensor :
    (A.twist χ).character = (A.tensor χ.toArtin).character := by
  rw [character_twist,character_tensor,χ.toArtin_character]


theorem twist_fixed (g : G) (x : A.V) :
    (A.twist χ).ρ g x = x ↔ A.ρ g x = (χ g)⁻¹ • x := by
  rw [eq_inv_smul_iff₀ (χ.ne_zero g)]
  rfl

omit [IsTopologicalGroup G] in
lemma eulerWith_of_acts (H : Subgroup G) (g : G) (hg)
    (c : qbar) (hc : A.Acts g c) :
    A.eulerWith H g hg =
      ((X + C (-c)) ^ Module.finrank qbar (A.invariants H)).reverse := by
  have e : A.onInvariants H g hg = 0 - (-c) • 1 := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change A.ρ g x.val = 0 - (-c) • x.val
    rw [hc.apply, neg_smul, sub_neg_eq_add, zero_add]
  rw [eulerWith, e, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero, pow_comp, X_comp]

omit [IsTopologicalGroup G] in
def stab (x : A.V) : Subgroup G where
  carrier := {g | A.ρ g x = x}
  one_mem' := by simp
  mul_mem' {g t} (h : A.ρ g x = x) (h' : A.ρ t x = x) := by
    show A.ρ _ _ = _
    rw [rho_mul_apply,h',h]
  inv_mem' {g} (h : A.ρ g x = x) := by
    show A.ρ _ _ = _
    conv_lhs => arg 2; rw [← h]
    rw [← rho_mul_apply,inv_mul_cancel,map_one]; rfl

lemma stab_closed (x : A.V) : IsClosed (A.stab x : Set G) :=
  (A.stab x).isClosed_of_isOpen ((A.stab x).isOpen_of_mem_nhds
    (Filter.mem_of_superset (A.isOpen_ker.mem_nhds A.ρ.ker.one_mem)
      (fun _ hg => LinearMap.congr_fun hg x)))

lemma onInvariants_finite [CompactSpace G] (H : Subgroup G) (g : G) (hg) :
    IsOfFinOrder (A.onInvariants H g hg) := by
  obtain ⟨n,hn,h⟩ := A.uniform_order
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
  rw [onInvariants, Module.End.pow_restrict]
  exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (h g) _)

end

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  (A B : Artin qbar (GK K)) (v : FinPlace K)
  {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p} {g : GK K}

omit [NumberField K] in
lemma normalizes_inertia (hg : IsGeoFrobK K ι g⁻¹) : g ∈ Subgroup.normalizer (inertiaAt K ι) :=
  decompAt_le_normalizer K ι ((decompAt K ι).inv_mem_iff.mp hg.mem_decompAt)

lemma mem_decomp_invariants (hg : IsGeoFrobK K ι g⁻¹) (x : A.V) :
    x ∈ A.invariants (decompAt K ι) ↔ x ∈ A.invariants (inertiaAt K ι) ∧ A.ρ g x = x := by
  rw [mem_invariants,mem_invariants]
  exact ⟨fun h => ⟨fun _ ht => h _ (inertiaAt_le_decompAt K ι ht),
    h g ((decompAt K ι).inv_mem_iff.mp hg.mem_decompAt)⟩,
    fun h _ ht => hg.decompAt_le (A.stab_closed x) h.1 ((A.stab x).inv_mem h.2) ht⟩

omit [NumberField K] in
lemma good_eulerWith (H : Subgroup (GK K)) (t : GK K) (ht) :
    Euler.Good (A.eulerWith H t ht) :=
  Euler.good_reverse_charpoly _ (A.onInvariants_finite H t ht)

lemma good_localPoly : Euler.Good (A.localPoly v) := A.good_eulerWith ..

lemma mult_eulerWith (hg : IsGeoFrobK K ι g⁻¹)
    (χ : CFT.GalChar K) (z : qbar) (hz : z ≠ 0) (e : χ.atPrime (finPlace K ι) = z) :
    rootMultiplicity z (A.eulerWith _ g (normalizes_inertia hg)) =
      (A.twist χ).localRank (finPlace K ι) := by
  have hu := (χ.atPrime_ne_zero_iff _).mp (e.symm ▸ hz)
  have hk := (χ.isUnramified_finPlace ι).mp hu
  have hχ := (hu.atPrime_eq hg).symm.trans e
  let I := A.invariants (inertiaAt K ι)
  let W := (A.onInvariants _ g (normalizes_inertia hg)).eigenspace z⁻¹
  have he : W.map I.subtype = ((A.twist χ).invariants (decompAt K ι) : Submodule qbar A.V) := by
    ext x
    have hi : x ∈ (A.twist χ).invariants (inertiaAt K ι) ↔ x ∈ I := by
      unfold I
      rw [mem_invariants,mem_invariants]
      exact forall_congr' fun t => forall_congr' fun ht => by
        rw [twist_fixed, show χ t = 1 from hk ht,inv_one,one_smul]
    rw [Submodule.mem_map,mem_decomp_invariants _ hg,hi,twist_fixed,hχ]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.prop,congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy)⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨x,hx⟩,Module.End.mem_eigenspace_iff.mpr (Subtype.ext h),rfl⟩
  rw [localRank_finPlace, eulerWith,
    Euler.mult_reverse_charpoly _ (A.onInvariants_finite ..) z hz]
  exact ((Submodule.equivMapOfInjective I.subtype I.subtype_injective W).trans
    (LinearEquiv.ofEq _ _ he)).finrank_eq

theorem mult_localPoly (χ : CFT.GalChar K) (z : qbar) (hz : z ≠ 0) (e : χ.atPrime v = z) :
    rootMultiplicity z (A.localPoly v) = (A.twist χ).localRank v := by
  simpa only [finPlace_pointAt] using!
    A.mult_eulerWith (arithFrobAt_spec K (pointAt v)) χ z hz (by rwa [finPlace_pointAt])

theorem localPoly_finPlace (hg : IsGeoFrobK K ι g⁻¹) :
    A.localPoly (finPlace K ι) = A.eulerWith _ g (normalizes_inertia hg) := by
  refine (A.good_localPoly _).ext (A.good_eulerWith ..) fun z hz => ?_
  obtain ⟨χ,e,-⟩ := CFT.exists_atPrime (finPlace K ι) z hz
  rw [mult_localPoly _ _ χ z hz.isUnit.ne_zero e, mult_eulerWith _ hg χ z hz.isUnit.ne_zero e]


lemma isAdditive_twistLocalRank (χ : CFT.GalChar K) :
    IsAdditive (fun A => (twist A χ).localRank v) where
  base := (localRank_congr v (B := null _ _) (by simp [character_twist])).trans (by simp)
  congr h := localRank_congr v (by rw [character_twist, character_twist,h])
  prod A B := by
    rw [← localRank_prod]
    exact localRank_congr v (by simp [character_twist,add_mul])

lemma isMultiplicative_localPoly :
    IsMultiplicative (fun A : Artin qbar (GK K) => A.localPoly v) where
  base := (good_localPoly ..).ext .one fun z hz => by
    obtain ⟨χ,e,-⟩ := CFT.exists_atPrime v z hz
    rw [mult_localPoly _ v χ z hz.isUnit.ne_zero e,(isAdditive_twistLocalRank v χ).base]
    exact (rootMultiplicity_eq_zero (by simp)).symm
  congr h := (good_localPoly ..).ext (good_localPoly ..) fun z hz => by
    obtain ⟨χ,e,-⟩ := CFT.exists_atPrime v z hz
    simp only [mult_localPoly _ v χ z hz.isUnit.ne_zero e]
    exact (isAdditive_twistLocalRank v χ).congr h
  prod A B := by
    have h := (A.good_localPoly v).mul (B.good_localPoly v)
    refine (good_localPoly ..).ext h fun z hz => ?_
    obtain ⟨χ,e,-⟩ := CFT.exists_atPrime v z hz
    rw [rootMultiplicity_mul h.ne]
    simp only [mult_localPoly _ v χ z hz.isUnit.ne_zero e]
    exact (isAdditive_twistLocalRank v χ).prod A B

theorem natDegree_localPoly : (A.localPoly v).natDegree ≤ A.dim := by
  rw [localPoly,eulerWith]
  refine (reverse_natDegree_le _).trans ?_
  rw [LinearMap.charpoly_natDegree]
  exact Submodule.finrank_le _

variable (χ : CFT.GalChar K)
open scoped Classical

omit [NumberField K] in
lemma invariants_char (H : Subgroup (GK K)) :
    Module.finrank qbar (χ.toArtin.invariants H) = if H ≤ χ.ker then 1 else 0 := by
  have he : Module.finrank qbar (χ.toArtin.invariants H) = χ.toArtin.dim ↔ H ≤ χ.ker := by
    rw [← χ.toArtin_ker, ← invariants_top_iff]
    exact ⟨Submodule.eq_top_of_finrank_eq, fun h => by rw [h,finrank_top]; rfl⟩
  have hl : Module.finrank qbar (χ.toArtin.invariants H) ≤ χ.toArtin.dim := Submodule.finrank_le _
  rw [χ.toArtin_dim] at he hl
  rw [← he]
  split
  · assumption
  · omega

lemma localRank_char : χ.toArtin.localRank v = if χ.Split v then 1 else 0 :=
  invariants_char ..

lemma localPoly_char :
    χ.toArtin.localPoly v = 1 - C (χ.atPrime v) * X := by
  rw [localPoly, eulerWith_of_acts _ _ _ _ _ (χ.acts _), invariants_char,
    CFT.Char.atPrime, CFT.Char.IsUnramified]
  have reverse_one : reverse (1 : Polynomial qbar) = 1 := by rw [← C_1, reverse_C]
  have reverse_X : reverse (X : Polynomial qbar) = 1 := by rw [← mul_one X, reverse_X_mul, reverse_one]
  split
  · rw [pow_one,reverse_add_C]
    simp [sub_eq_add_neg, reverse_X]
    exact neg_mul _ _
  · simp [reverse_one]

end Artin

end OAI.NumberTheory.Transcendence
