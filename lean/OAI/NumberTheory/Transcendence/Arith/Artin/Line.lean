module

public import OAI.NumberTheory.Transcendence.Arith.Artin.ScalarAction
public import OAI.NumberTheory.Transcendence.Arith.Artin.Galois

/-!
# Lines and eigenspaces

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation Arith

variable {G : Type} [Group G] [TopologicalSpace G]

namespace Artin

variable (A : Artin qbar G) (χ : CFT.Char G)

/-- One-dimensional representations are characters. -/
theorem exists_char (h : A.dim = 1) : ∃ χ : CFT.Char G, A.character = χ := by
  let χ : G →* qbar := {
    toFun := A.character
    map_one' := by rw [character_one, h, Nat.cast_one]
    map_mul' := fun g t => (A.acts_of_dim_one h g).mul_character t
  }
  refine ⟨⟨χ, ?_⟩, rfl⟩
  convert A.isOpen_ker using 1
  ext g
  change A.character g = 1 ↔ g ∈ A.ρ.ker
  rw [← acts_one]
  exact ⟨fun he => he ▸ A.acts_of_dim_one h g,
    fun he => by rw [he.character, h, Nat.cast_one, one_mul]⟩

theorem exists_toArtin (h : A.dim = 1) :
    ∃ χ : CFT.Char G, A.character = χ.toArtin.character := by
  simpa only [CFT.Char.toArtin_character] using A.exists_char h


/-- Space of vectors transforming by a character. -/
def weight : Submodule qbar A.V where
  carrier := {x | ∀ g, A.ρ g x = χ g • x}
  zero_mem' g := by rw [map_zero, smul_zero]
  add_mem' hx hy g := by rw [map_add, hx, hy, smul_add]
  smul_mem' c x hx g := by rw [map_smul, hx, smul_comm]

theorem mem_weight {x : A.V} :
    x ∈ A.weight χ ↔ ∀ g, A.ρ g x = χ g • x := Iff.rfl

@[simp] theorem weight_one : A.weight 1 = A.ρ.invariants := by
  ext; rw [mem_weight, mem_invariants]; simp

/-- Maps from a character pick out vectors of that weight. -/
def homWeight : χ.toArtin.Hom A ≃ₗ[qbar] A.weight χ where
  toFun f := ⟨f (1 : qbar), fun g => by rw [← f.map_rho, ← map_smul]; rfl⟩
  invFun x := ⟨LinearMap.toSpanSingleton qbar A.V x.val, fun g =>
    LinearMap.ext fun c => by
      change qbar at c
      change (χ g * c) • x.val = A.ρ g (c • x.val)
      rw [map_smul, x.prop g, smul_smul, mul_comm]⟩
  left_inv f := DFunLike.ext _ _ fun c => by
    change qbar at c
    change c • f (1 : qbar) = f c
    rw [← map_smul]
    exact congrArg f (mul_one c)
  right_inv x := Subtype.ext (one_smul qbar x.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


@[simp] theorem homWeight_apply (f : χ.toArtin.Hom A) :
    (A.homWeight χ f).val = f (1 : qbar) := rfl

theorem pair_char :
    χ.toArtin.pair A = Module.finrank qbar (A.weight χ) :=
  (A.homWeight χ).finrank_eq

theorem pair_char_pos_iff :
    0 < χ.toArtin.pair A ↔ ∃ x ∈ A.weight χ, x ≠ 0 := by
  rw [pair_char, Module.finrank_pos_iff, nontrivial_iff_exists_ne 0]
  exact ⟨fun ⟨x,h⟩ => ⟨x,x.prop,fun e => h (Subtype.ext e)⟩,
    fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,fun e => h (congrArg Subtype.val e)⟩⟩

theorem weight_independent {ι : Type*} (c : ι → CFT.Char G) (hc : Function.Injective c)
    (x : ι → A.V) (s : Finset ι) (hx : ∀ i ∈ s, x i ∈ A.weight (c i))
    (he : ∑ i ∈ s, x i = 0) : ∀ i ∈ s, x i = 0 := by
  have hl : LinearIndependent qbar (fun i => (c i : G → qbar)) :=
    (linearIndependent_monoidHom G qbar).comp (CFT.Char.toMonoidHom ∘ c)
      (CFT.Char.injective_toMonoidHom.comp hc)
  intro i hi
  refine (Module.forall_dual_apply_eq_zero_iff qbar _).mp fun f =>
    linearIndependent_iff'.mp hl s (fun j => f (x j)) ?_ i hi
  funext g
  rw [Finset.sum_apply, Pi.zero_apply]
  calc
    _ = ∑ j ∈ s, f (A.ρ g (x j)) := Finset.sum_congr rfl fun j hj => by
      rw [hx j hj g, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    _ = 0 := by rw [← map_sum, ← map_sum, he, map_zero, map_zero]

end Artin

namespace Arith.CFT.Char

variable (χ ψ : CFT.Char G)

theorem acts (g : G) : χ.toArtin.Acts g (χ g) := rfl

instance toArtin_irred : χ.toArtin.Irred :=
  Artin.irred_of_dim_one _ χ.toArtin_dim

def irr : Artin.Irr qbar G :=
  .ofRep _ χ.toArtin_irred

@[simp] theorem character_irr : χ.irr.character = χ := χ.toArtin_character

@[simp] theorem irr_inj : χ.irr = ψ.irr ↔ χ = ψ := by
  rw [← Artin.Irr.character_inj, character_irr, character_irr, DFunLike.coe_fn_eq]

theorem irr_injective : Function.Injective (irr (G := G)) :=
  fun _ _ => (irr_inj ..).mp

theorem toArtin_comp {H : Type} [Group H] [TopologicalSpace H]
    (f : H →* G) (hf : Continuous f) :
    (χ.comp f hf).toArtin = χ.toArtin.comp f hf := rfl

theorem toArtin_restrict (S : Subgroup G) :
    (χ.restrict S).toArtin = χ.toArtin.restrict S := rfl

@[simp] theorem character_toArtin_inj :
    χ.toArtin.character = ψ.toArtin.character ↔ χ = ψ := by
  rw [toArtin_character, toArtin_character, DFunLike.coe_fn_eq]


variable [IsTopologicalGroup G]

theorem character_toArtin_mul :
    (χ * ψ).toArtin.character = (χ.toArtin.tensor ψ.toArtin).character := by
  rw [Artin.character_tensor, toArtin_character, toArtin_character, toArtin_character]
  rfl

theorem character_toArtin_inv :
    χ⁻¹.toArtin.character = χ.toArtin.dual.character := by
  ext; simp

variable [CompactSpace G]

@[simp] theorem irr_inv : χ⁻¹.irr = χ.irr.dual := by
  ext; simp

@[simp] theorem mult_irr (A : Artin qbar G) :
    A.mult χ.irr = χ.toArtin.pair A :=
  Artin.mult_ofRep ..

open scoped Classical in
theorem pair_toArtin :
    χ.toArtin.pair ψ.toArtin = if χ = ψ then 1 else 0 := by
  rw [χ.toArtin_irred.pair_eq ψ.toArtin_irred]
  simp

end Arith.CFT.Char

namespace Artin

variable [IsTopologicalGroup G] [CompactSpace G] (A : Artin qbar G)

theorem exists_pair_char_pos [IsMulCommutative G] (hp : 0 < A.dim) :
    ∃ χ : CFT.Char G, 0 < χ.toArtin.pair A := by
  obtain ⟨B,h,f,hf⟩ := A.exists_irred hp
  obtain ⟨χ,hχ⟩ := B.exists_toArtin h.dim_of_comm
  exact ⟨χ, by rw [← pair_congr_left A hχ]; exact h.pair_pos_iff.mpr ⟨f,hf⟩⟩

end Artin

end OAI.NumberTheory.Transcendence
