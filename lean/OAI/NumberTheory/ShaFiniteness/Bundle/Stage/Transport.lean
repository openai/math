module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps

/-!
# Transport along injective or invertible maps
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

open OAI.NumberTheory.HeckeWeil.AR Function

variable {C : Stage} {X Y : C.Obj} {f : X ⟶ₒ Y}

theorem map_le_map_iff (hf : Injective f) {U V : X.Cut} :
    f.map U ≤ f.map V ↔ U ≤ V := by rw [gc, comap_map_of_injective hf]

theorem map_injective (hf : Injective f) : Injective f.map :=
  (show LeftInverse f.comap f.map from comap_map_of_injective hf).injective

theorem map_inf_of_injective (hf : Injective f) (U V : X.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V := by
  rw [← map_inf_comap, comap_map_of_injective hf]

theorem gap_map_eq (hf : Injective f) (U V : X.Cut) :
    gap (f.map U) (f.map V) = gap U V := by rw [gap_map, comap_map_of_injective hf]

/-- Commuting square transporting a preimage. -/
theorem map_comap_eq {X' Y' : C.Obj} {a : X ⟶ₒ X'} {b : Y ⟶ₒ Y'} {g : X' ⟶ₒ Y'}
    (ha : Surjective a) (hb : Injective b) (h : g.comp a = b.comp f) (V : Y.Cut) :
    a.map (f.comap V) = g.comap (b.map V) := by
  conv => rhs; rw [← map_comap_of_surjective ha (g.comap _)]
  rw [← comp_comap, h, comp_comap, comap_map_of_injective hb]

theorem bijective_of_comp {g : Y ⟶ₒ X}
    (h₁ : g.comp f = X.id) (h₂ : f.comp g = Y.id) :
    Bijective f :=
  ⟨(show LeftInverse g f from fun x => DFunLike.congr_fun h₁ x).injective,
   (show RightInverse g f from fun x => DFunLike.congr_fun h₂ x).surjective⟩

variable [C.Full]

theorem surjective_of_injective (hf : Injective f) (h : X.vol = Y.vol) :
    Surjective f := by
  refine range_eq_top.mp (eq_of_len_eq le_top ?_)
  rw [← map_top, len_map_of_injective hf]
  exact h

theorem Stable.map_eq {g : X ⟶ₒ X} {U : X.Cut} (h : g.Stable U) (hg : Injective g) :
    g.map U = U := eq_of_len_eq h (len_map_of_injective hg _)

theorem Stable.comap_eq {g : X ⟶ₒ X} {U : X.Cut} (h : g.Stable U) (hg : Injective g) :
    g.comap U = U := by simpa only [h.map_eq hg] using comap_map_of_injective hg U

/-- Rank isomorphism on cuts induced by a bijective morphism. -/
def rIso (f : X ⟶ₒ Y) (hf : Bijective f) : RIso X.Cut Y.Cut where
  toOrderIso := {
    toFun := f.map
    invFun := f.comap
    left_inv := comap_map_of_injective hf.1
    right_inv := map_comap_of_surjective hf.2
    map_rel_iff' := map_le_map_iff hf.1
  }
  len_eq := len_map_of_injective hf.1

@[simp] theorem rIso_apply (hf : Bijective f) (U) : f.rIso hf U = f.map U := rfl

section Action

variable {G : Type*} [Group G] (f : G → (X ⟶ₒ X)) (h₁ : f 1 = 1)
  (h₂ : ∀ g k, f (g * k) = f g * f k)

omit [C.Full] in
include h₁ h₂ in
theorem bijective_action (g : G) : Bijective (f g) := by
  refine bijective_of_comp (g := f g⁻¹) ?_ ?_
  · change f _ * f _ = 1
    rw [← h₂, inv_mul_cancel, h₁]
  · change f _ * f _ = 1
    rw [← h₂, mul_inv_cancel, h₁]

def actCuts : G →* RIso X.Cut X.Cut where
  toFun g := (f g).rIso (bijective_action f h₁ h₂ g)
  map_one' := RIso.ext fun U => by
    change (f 1).map U = U
    rw [h₁, one_map]
  map_mul' g k := RIso.ext fun U => by
    change (f (g * k)).map U = (f g).map ((f k).map U)
    rw [h₂, mul_map]

theorem actCuts_apply (g : G) (U) : actCuts f h₁ h₂ g U = (f g).map U := rfl

end Action

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom
