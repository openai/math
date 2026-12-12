module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Regular
public import OAI.NumberTheory.Transcendence.Groups.Group.Defs

/-!
# Regularity for group operations

Instances of regular group operations on subgroups and regularity of
homomorphisms built via some basic operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]

section Subgroup

variable [Group X]

instance [RegularMul X] (G : Subgroup X) : RegularMul G where
  regular_mul := regular_subtype_iff.mpr (regular_fst.subtype_val.mul regular_snd.subtype_val)

instance [RegularInv X] (G : Subgroup X) : RegularInv G where
  regular_inv := regular_subtype_iff.mpr regular_subtype_val.inv

instance [SMul X Y] [RegularSMul X Y] (G : Subgroup X) : RegularSMul G Y where
  regular_smul := regular_fst.subtype_val.smul regular_snd

@[fun_prop] theorem regular_subgroup_subtype (G : Subgroup X) : Regular G.subtype :=
  regular_subtype_val

@[fun_prop] theorem regular_subgroup_inclusion {G H : Subgroup X} (h : G ≤ H) :
    Regular (Subgroup.inclusion h) :=
  regular_inclusion h

end Subgroup

/-! ### Constructions of homomorphisms -/

section

variable [MulOneClass X] [MulOneClass Y] [MulOneClass Z]

@[fun_prop]
theorem Regular.monoidHom_restrict {S : Type*} [SetLike S X] [SubmonoidClass S X]
    {f : X →* Y} (hf : Regular f) (s : S) :
    Regular (f.domRestrict s) :=
  hf.comp regular_subtype_val

@[fun_prop]
theorem Regular.monoidHom_codRestrict {S : Type*} [SetLike S Y] [SubmonoidClass S Y]
    {f : X →* Y} (hf : Regular f) (s : S) (h : ∀ x, f x ∈ s) :
    Regular (f.codRestrict s h) :=
  regular_subtype_iff.mpr hf

@[fun_prop]
theorem Regular.monoidHom_comp {g : Y →* Z} {f : X →* Y} (hg : Regular g) (hf : Regular f) :
    Regular (g.comp f) :=
  hg.comp hf

@[fun_prop]
theorem regular_monoidHom_id : Regular (MonoidHom.id X) := regular_id

@[fun_prop]
theorem regular_monoidHom_one : Regular (1 : X →* Y) := regular_const

@[fun_prop]
theorem regular_monoidHom_fst : Regular (MonoidHom.fst X Y) := regular_fst

@[fun_prop]
theorem regular_monoidHom_snd : Regular (MonoidHom.snd X Y) := regular_snd

@[fun_prop]
theorem regular_monoidHom_inl : Regular (MonoidHom.inl X Y) :=
  regular_id.prodMk regular_const

@[fun_prop]
theorem regular_monoidHom_inr : Regular (MonoidHom.inr X Y) :=
  regular_const.prodMk regular_id

@[fun_prop]
theorem Regular.monoidHom_prod {f : X →* Y} {g : X →* Z} (hf : Regular f) (hg : Regular g) :
    Regular (f.prod g) :=
  hf.prodMk hg

@[fun_prop]
theorem Regular.monoidHom_prodMap {W : Type} [Preaffine W] [MulOneClass W]
    {f : X →* Y} {g : W →* Z} (hf : Regular f) (hg : Regular g) :
    Regular (f.prodMap g) :=
  (hf.comp regular_fst).prodMk (hg.comp regular_snd)

@[fun_prop]
theorem regular_monoidHom_pi {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
    [∀ i, MulOneClass (A i)] {f : ∀ i, X →* (A i)}
    (hf : ∀ i, Regular (f i)) :
    Regular (MonoidHom.pi f) :=
  regular_pi hf

end

@[fun_prop]
theorem Regular.monoidHom_mul [MulOneClass X] [CommMonoid Y] [RegularMul Y]
    {f g : X →* Y} (hf : Regular f) (hg : Regular g) :
    Regular (f * g : X →* Y) :=
  hf.mul hg

@[fun_prop]
theorem Regular.monoidHom_inv [MulOneClass X] [CommGroup Y] [RegularInv Y]
    {f : X →* Y} (hf : Regular f) :
    Regular (f⁻¹ : X →* Y) :=
  hf.inv

section

variable [Group X] [Group Y]

@[fun_prop]
theorem Regular.subgroupMap {f : X →* Y} (hf : Regular f) (G : Subgroup X) :
    Regular (f.subgroupMap G) :=
  regular_subtype_iff.mpr (hf.comp regular_subtype_val)

@[fun_prop]
theorem Regular.subgroupComap {f : X →* Y} (hf : Regular f) (G : Subgroup Y) :
    Regular (f.subgroupComap G) :=
  regular_subtype_iff.mpr (hf.comp regular_subtype_val)

@[fun_prop]
theorem Regular.monoidHom_rangeRestrict {f : X →* Y} (hf : Regular f) :
    Regular f.rangeRestrict :=
  regular_subtype_iff.mpr hf

end

@[fun_prop]
theorem Regular.mulEquiv_toMonoidHom [MulOneClass X] [MulOneClass Y]
    {f : X ≃* Y} (hf : Regular f) : Regular (f : X →* Y) :=
  hf

/-! ### Conjugation and commutators -/

section

variable [Group Y] [RegularMul Y] [RegularInv Y]

@[fun_prop]
theorem Regular.mulAut_conj {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => MulAut.conj (f x) (g x) :=
  (hf.mul hg).mul hf.inv

@[fun_prop]
theorem Regular.mulAut_conjNormal {H : Subgroup Y} [H.Normal] {f : X → Y} {g : X → H}
    (hf : Regular f) (hg : Regular g) :
    Regular fun x => MulAut.conjNormal (f x) (g x) :=
  regular_subtype_iff.mpr (hf.mulAut_conj hg.subtype_val)

open scoped commutatorElement in
@[fun_prop]
theorem Regular.commutatorElement {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => ⁅f x, g x⁆ :=
  ((hf.mul hg).mul hf.inv).mul hg.inv

end


end OAI.NumberTheory.Transcendence.Groups
