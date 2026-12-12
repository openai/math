module

public import OAI.NumberTheory.Transcendence.Arith.Galois

/-!
# Characters

Characters valued in the algebraic numbers (`qbar`) with open kernel.
Used for reciprocity; range not required to be finite (automatic over compact
domains).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology

/-- Character into `qbar` with open kernel. -/
structure Char (G : Type*) [Group G] [TopologicalSpace G] extends G →* qbar where
  isOpen_ker : IsOpen (toMonoidHom.ker : Set G)

/-- A (finite order, continuous) character of the absolute Galois group. -/
abbrev GalChar (K : IntermediateField ℚ ℂ) := Char (GK K)

namespace Char

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

lemma injective_toMonoidHom : Function.Injective (toMonoidHom (G := G)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

instance : FunLike (Char G) G qbar where
  coe χ := χ.toMonoidHom
  coe_injective _ _ h := injective_toMonoidHom (DFunLike.coe_injective h)

instance : MonoidHomClass (Char G) G qbar where
  map_one χ := map_one χ.toMonoidHom
  map_mul χ := map_mul χ.toMonoidHom

variable (χ : Char G)

@[simp] lemma coe_toMonoidHom : (χ.toMonoidHom : G → qbar) = χ := rfl

@[ext] lemma ext {χ ψ : Char G} (h : ∀ g, χ g = ψ g) : χ = ψ :=
  DFunLike.ext _ _ h

/-- Character valued in units. -/
def toUnits : G →* (↥qbar)ˣ := χ.toMonoidHom.toHomUnits

@[simp] lemma coe_toUnits (g : G) : (χ.toUnits g : qbar) = χ g := rfl

@[simp] lemma ker_toUnits : χ.toUnits.ker = χ.ker := by
  ext; simp [Units.ext_iff]

@[simp] lemma ne_zero (g : G) : χ g ≠ 0 := (χ.toUnits g).ne_zero

lemma mem_ker {g : G} : g ∈ χ.ker ↔ χ g = 1 := Iff.rfl

/-- Pull back a character along a continuous homomorphism. -/
def comp (f : H →* G) (hf : Continuous f) : Char H where
  toMonoidHom := χ.toMonoidHom.comp f
  isOpen_ker := χ.isOpen_ker.preimage hf

@[simp] lemma comp_apply (f : H →* G) (hf : Continuous f) (g : H) :
    χ.comp f hf g = χ (f g) := rfl

variable [IsTopologicalGroup G]

lemma locallyConstant_aux {M : Type*} [MulOneClass M] (χ : G →* M)
    (h : IsOpen (χ.ker : Set G)) : IsLocallyConstant χ := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun x =>
    ⟨_, h.preimage (continuous_const (y := x⁻¹) |>.mul continuous_id), ?_, fun x' hx => ?_⟩
  · change x⁻¹ * x ∈ χ.ker
    simp
  · change χ (x⁻¹ * x') = 1 at hx
    calc χ x' = χ (x * (x⁻¹ * x')) := by simp
         _ = χ x := by rw [map_mul, hx, mul_one]

lemma locallyConstant : IsLocallyConstant χ :=
  locallyConstant_aux χ.toMonoidHom χ.isOpen_ker

lemma locallyConstant_toUnits : IsLocallyConstant χ.toUnits :=
  locallyConstant_aux _ (by rw [ker_toUnits]; exact χ.isOpen_ker)

@[fun_prop] lemma continuous : Continuous χ := χ.locallyConstant.continuous

lemma finite_range [CompactSpace G] : (Set.range χ).Finite := χ.locallyConstant.range_finite

instance : One (Char G) := ⟨⟨1, by simp⟩⟩

instance : Mul (Char G) :=
  ⟨fun χ ψ => ⟨χ.toMonoidHom * ψ.toMonoidHom, (χ.locallyConstant.mul ψ.locallyConstant) {1}⟩⟩

instance : Inv (Char G) :=
  ⟨fun χ => ⟨(invMonoidHom : qbar →* qbar).comp χ.toMonoidHom, χ.locallyConstant.inv {1}⟩⟩

omit [IsTopologicalGroup G] in
@[simp] lemma one_apply (g : G) : (1 : Char G) g = 1 := rfl
@[simp] lemma mul_apply (ψ : Char G) (g : G) : (χ * ψ) g = χ g * ψ g := rfl
@[simp] lemma inv_apply (g : G) : (χ⁻¹) g = (χ g)⁻¹ := rfl

instance : CommGroup (Char G) where
  mul_assoc _ _ _ := ext fun _ => mul_assoc ..
  one_mul _ := ext fun _ => one_mul _
  mul_one _ := ext fun _ => mul_one _
  inv_mul_cancel χ := ext fun g => inv_mul_cancel₀ (χ.ne_zero g)
  mul_comm _ _ := ext fun _ => mul_comm ..

/-- Evaluation at an element as a homomorphism on character group. -/
def eval (g : G) : Char G →* qbar where
  toFun χ := χ g
  map_one' := one_apply g
  map_mul' χ ψ := χ.mul_apply ψ g

@[simp] lemma eval_apply (g : G) : eval g χ = χ g := rfl
@[simp] lemma div_apply (ψ : Char G) (g : G) : (χ / ψ) g = χ g / ψ g := map_div (eval g) ..
@[simp] lemma pow_apply (n : ℕ) (g : G) : (χ ^ n) g = χ g ^ n := map_pow (eval g) ..
@[simp] lemma zpow_apply (n : ℤ) (g : G) : (χ ^ n) g = χ g ^ n := map_zpow (eval g) ..

@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Char G) (g : G) :
    (∏ i ∈ s, f i) g = ∏ i ∈ s, f i g := map_prod (eval g) ..

lemma finiteIndex_ker [CompactSpace G] : χ.ker.FiniteIndex := by
  let := QuotientGroup.discreteTopology_iff.mpr χ.isOpen_ker
  have : Finite (G ⧸ χ.ker) := finite_of_compact_of_discrete
  exact ⟨Nat.card_pos.ne'⟩

omit [IsTopologicalGroup G] in
lemma isCyclic_quotient (h : χ.ker.FiniteIndex) : IsCyclic (G ⧸ χ.ker) := by
  apply isCyclic_of_injective_ringHom (QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl)
  rw [injective_iff_map_eq_one]
  rintro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact (QuotientGroup.eq_one_iff (N := χ.ker) g).mpr

lemma orderOf_eq (h : χ.ker.FiniteIndex) : orderOf χ = χ.ker.index := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    refine ext fun g => ?_
    rw [one_apply, pow_apply, ← map_pow]
    exact χ.ker.pow_index_mem g
  have := χ.isCyclic_quotient h
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G ⧸ χ.ker)
  rw [Subgroup.index, ← hx]
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [χ.mem_ker, map_pow, ← pow_apply, pow_orderOf_eq_one, one_apply]

lemma orderOf_pos [CompactSpace G] : 0 < orderOf χ :=
  (χ.orderOf_eq χ.finiteIndex_ker).symm ▸ Nat.pos_of_ne_zero χ.finiteIndex_ker.index_ne_zero

omit [IsTopologicalGroup G] in
/-- Galois action on values. -/
def twist (σ : GQ) : Char G where
  toMonoidHom := σ.toMonoidHom.comp χ.toMonoidHom
  isOpen_ker := by
    convert χ.isOpen_ker using 1
    ext g
    change σ (χ g) = 1 ↔ _
    rw [← map_one σ, σ.injective.eq_iff]
    rfl

omit [IsTopologicalGroup G] in
@[simp] lemma twist_apply (σ : GQ) (g : G) : χ.twist σ g = σ (χ g) := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma ker_twist (σ : GQ) : (χ.twist σ).ker = χ.ker := by
  ext; simp

omit [IsTopologicalGroup G] in
/-- Restriction to a subgroup. -/
def restrict (S : Subgroup G) : Char S :=
  χ.comp S.subtype continuous_subtype_val

omit [IsTopologicalGroup G] in
@[simp] lemma restrict_apply (S : Subgroup G) (g : S) : χ.restrict S g = χ g := rfl

end Char

namespace GalChar

variable {K L : IntermediateField ℚ ℂ}

/-- Restriction to an overfield's Galois group. -/
def baseChange (χ : GalChar K) (h : K ≤ L) : GalChar L :=
  χ.comp (Subgroup.inclusion (GK_antitone h)) (continuous_subtype_val.subtype_mk _)

@[simp] lemma baseChange_apply (χ : GalChar K) (h : K ≤ L) (g : GK L) :
    χ.baseChange h g = χ (Subgroup.inclusion (GK_antitone h) g) := rfl

end GalChar

end OAI.NumberTheory.Transcendence.Arith.CFT
