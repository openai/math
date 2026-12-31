module

public import OAI.NumberTheory.Langlands.SmRep.Defs

/-!
# Basic constructions on smooth representations

Subrepresentations, quotients, pullback, tensor, dual smooth vectors.

Bundled representation constructors here generally use `instance_reducible`:
this makes the definitional equality on underlying vector spaces available
at `.instances` transparency without fully unfolding the constructor at
`.reducible`. For heavy composites consider leaving your resulting definition
at default reducibility, to keep TC search fast.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

@[instance_reducible]
def sub (π : SmRep G) (S : π.Sub) : SmRep G where
  V := S.toSubmodule
  ρ := π.ρ.subrepresentation S.toSubmodule S.stable
  smooth x := (π.smooth x).mono fun _ h => Subtype.ext h

@[instance_reducible]
def quot (π : SmRep G) (S : π.Sub) : SmRep G where
  V := π.V ⧸ S.toSubmodule
  ρ := π.ρ.quotient S.toSubmodule S.stable
  smooth x := by
    obtain ⟨y, rfl⟩ := S.toSubmodule.mkQ_surjective x
    exact (π.smooth y).mono fun _ h => congr_arg S.toSubmodule.mkQ h

namespace Sub

variable {π : SmRep G} (S : π.Sub)

def incl : (π.sub S).Hom π := ⟨S.toSubmodule.subtype, fun _ _ => rfl⟩

def proj : π.Hom (π.quot S) := ⟨S.toSubmodule.mkQ, fun _ _ => rfl⟩

lemma ses : SES S.incl S.proj where
  injective := Subtype.val_injective
  exact y := by
    constructor
    · intro h
      exact ⟨⟨y, Submodule.Quotient.mk_eq_zero S.toSubmodule |>.mp h⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr x.property
  surjective := S.toSubmodule.mkQ_surjective

end Sub

@[instance_reducible]
def pull (π : SmRep G) (f : H →ₜ* G) : SmRep H where
  V := π
  ρ := π.ρ.comp f.toMonoidHom
  smooth x :=
    (show Tendsto f (𝓝 1) (𝓝 1) by simpa using (map_continuous f).tendsto 1).eventually
      (π.smooth x)

lemma pull_ρ (π : SmRep G) (f : H →ₜ* G) (h : H) (x : π) :
    (π.pull f).ρ h x = π.ρ (f h) x := rfl

variable (G) in
@[instance_reducible]
def trivial (V : Type) [AddCommGroup V] [Module ℂ V] : SmRep G where
  V := V
  ρ := .trivial ℂ G V
  smooth _ := Eventually.of_forall fun _ => rfl

open scoped TensorProduct

@[instance_reducible]
def tensor (π σ : SmRep G) : SmRep G where
  V := π.V ⊗[ℂ] σ.V
  ρ := π.ρ.tprod σ.ρ
  smooth x := by
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      filter_upwards [π.smooth x, σ.smooth y] with g hx hy
      simp [Representation.tprod, hx, hy]
    | add x y hx hy =>
      filter_upwards [hx, hy] with g hx hy
      rw [map_add, hx, hy]

lemma tensor_ρ_tmul (π σ : SmRep G) (g : G) (x : π) (y : σ) :
    (π.tensor σ).ρ g (x ⊗ₜ[ℂ] y) = π.ρ g x ⊗ₜ[ℂ] σ.ρ g y := by
  exact TensorProduct.map_tmul _ _ _ _

@[instance_reducible]
def outer (π : SmRep G) (σ : SmRep H) : SmRep (G × H) :=
  (π.pull (.fst G H)).tensor (σ.pull (.snd G H))

lemma outer_ρ_tmul (π : SmRep G) (σ : SmRep H) (g : G × H) (x : π) (y : σ) :
    (π.outer σ).ρ g (x ⊗ₜ[ℂ] y) = π.ρ g.1 x ⊗ₜ[ℂ] σ.ρ g.2 y :=
  TensorProduct.map_tmul _ _ _ _

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def smoothVectors (ρ : Representation ℂ G V) : Submodule ℂ V where
  carrier := {x | ∀ᶠ g in 𝓝 1, ρ g x = x}
  zero_mem' := Eventually.of_forall fun g => map_zero _
  add_mem' hx hy := (hx.and hy).mono fun _ h => by rw [map_add, h.1, h.2]
  smul_mem' _ _ hx := hx.mono fun _ h => by rw [map_smul, h]

variable [IsTopologicalGroup G]

lemma smoothVectors_stable (ρ : Representation ℂ G V) (g : G) {x : V}
    (hx : x ∈ smoothVectors ρ) : ρ g x ∈ smoothVectors ρ := by
  have h : Tendsto (fun k => g⁻¹ * k * g) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun k => g⁻¹ * k * g) := by fun_prop
    simpa using hc.tendsto 1
  change ∀ᶠ k in 𝓝 1, ρ k x = x at hx
  exact (h.eventually hx).mono fun k hk => by
    rw [← Module.End.mul_apply, ← map_mul]
    calc
      ρ (k * g) x = ρ g (ρ (g⁻¹ * k * g) x) := by
        rw [← Module.End.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel_left]
      _ = _ := congr_arg _ hk

@[instance_reducible]
def smoothPart (ρ : Representation ℂ G V) : SmRep G where
  V := smoothVectors ρ
  ρ := ρ.subrepresentation _ (smoothVectors_stable ρ)
  smooth x :=
    (show ∀ᶠ g in 𝓝 1, ρ g x = (x : V) from x.property).mono fun _ h => Subtype.ext h

@[instance_reducible]
def dual (π : SmRep G) : SmRep G := smoothPart π.ρ.dual

/-- Evaluation of smooth duals. (There is no reliance on coercions for this.) -/
def eval (π : SmRep G) : π.dual →ₗ[ℂ] Module.Dual ℂ π :=
  (smoothVectors _).subtype

lemma eval_ρ (π : SmRep G) (g : G) (l : π.dual) (x : π) :
    π.eval (π.dual.ρ g l) x = π.eval l (π.ρ g⁻¹ x) := rfl

lemma eval_injective (π : SmRep G) : Function.Injective π.eval := Subtype.val_injective

end OAI.NumberTheory.Langlands.SmRep
