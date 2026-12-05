module

public import OAI.Yamabe.Manifolds.Space.Smoothness
public import OAI.Yamabe.NormedInstances.Basic

namespace OAI

/-!
# Smooth groups and smooth homomorphisms
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds
open Set Filter Topology
open scoped Yamabe.NormedInstances

universe u v

/-- A group that's a smooth space with smooth multiplication and inversion. -/
class SmoothGroup (G : Type*) [outParam (Group G)] [outParam (TopologicalSpace G)]
    [outParam (Space G)] : Prop where
  smooth_mul : Smooth ⊤ (fun p : G × G ↦ p.1 * p.2)
  smooth_inv : Smooth ⊤ (fun g : G ↦ g⁻¹)

/-- Smooth group homomorphism. (Doesn't require `SmoothGroup`.) -/
structure SmoothGroupHom (G H : Type*)
    [Group G] [TopologicalSpace G] [Space G]
    [Group H] [TopologicalSpace H] [Space H] extends G →* H where
  smooth' : Smooth ⊤ toFun

/-- Smooth group homomorphisms. -/
scoped infixr:25 " →G " => SmoothGroupHom

namespace SmoothGroupHom

variable {G H K : Type*}
  [Group G] [TopologicalSpace G] [Space G]
  [Group H] [TopologicalSpace H] [Space H]
  [Group K] [TopologicalSpace K] [Space K]

theorem toMonoidHom_injective :
    Function.Injective (toMonoidHom : (G →G H) → _) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

instance : FunLike (G →G H) G H where
  coe f := f.toFun
  coe_injective _ _ h := toMonoidHom_injective (DFunLike.coe_injective h)

instance : MonoidHomClass (G →G H) G H where
  map_one f := f.map_one'
  map_mul f := f.map_mul'

theorem smooth (f : G →G H) : Smooth ⊤ f := f.smooth'

@[ext]
theorem ext {f g : G →G H} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

@[simp] theorem coe_toMonoidHom (f : G →G H) : ⇑f.toMonoidHom = f := rfl

@[simp] theorem coe_mk (f : G →* H) (hf : Smooth ⊤ f) : ⇑(mk f hf) = f := rfl

-- Prefer evaluations over rewriting to compositions.
@[simp] theorem toFun_eq_coe (f : G →G H) : f.toFun = f := rfl

end SmoothGroupHom
end Yamabe.Manifolds

end

end

end OAI
