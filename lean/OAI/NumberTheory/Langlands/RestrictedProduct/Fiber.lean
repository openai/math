module

public import OAI.NumberTheory.Langlands.RestrictedProduct.Topology

/-!
# Grouping by fibers in restricted products

Even for infinite fibers there is a continuous forward map grouping
factors into ordinary products; for finite fibers it is a homeomorphism.
-/

@[expose] public section

open Filter Set Topology

namespace OAI.NumberTheory.Langlands.RestrictedProduct
open _root_.RestrictedProduct

variable {ι κ : Type*} {R : ι → Type*} {A : (i : ι) → Set (R i)} (f : ι → κ)

theorem eventually_fiber {p : ι → Prop} (h : ∀ᶠ i in cofinite, p i) :
    ∀ᶠ k in cofinite, ∀ i : {i // f i = k}, p i := by
  rw [eventually_cofinite] at h ⊢
  apply (h.image f).subset
  intro k hk
  obtain ⟨i, hi⟩ := not_forall.mp hk
  exact ⟨i, hi, i.property⟩

theorem eventually_prod_fiber {X : Type*} {l : Filter X} {p : X → ι → Prop}
    (h : ∀ᶠ z in l ×ˢ cofinite, p z.1 z.2) :
    ∀ᶠ z in l ×ˢ cofinite, ∀ i : {i // f i = z.2}, p z.1 i := by
  obtain ⟨U, hU, s, hs, h⟩ := mem_prod_iff.mp h
  refine mem_prod_iff.mpr ⟨U, hU, _, eventually_fiber f hs, ?_⟩
  exact fun z hz i => h (a := (z.1, i)) ⟨hz.1, hz.2 i⟩

local notation "F" k => {i // f i = k}
local notation "P" => Πʳ i, [R i, A i]
set_option quotPrecheck false in
local notation "Q" => Πʳ k, [(∀ i : F k, R i), {x | ∀ i : F k, x i ∈ A i}]

/-- Group factors. -/
def fiber (x : P) : Q :=
  ⟨fun _ i => x i, eventually_fiber f x.eventually⟩

@[simp] theorem fiber_apply (x : P) (k : κ) (i : F k) : fiber f x k i = x i := rfl

theorem continuous_fiber [∀ i, TopologicalSpace (R i)] (hA : ∀ i, IsOpen (A i)) :
    Continuous (fiber f : P → Q) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto (fun k => tendsto_pi_nhds.mpr fun i => (continuous_eval i.val).tendsto x)
    (eventually_prod_fiber f (p := fun x : P => fun i => x i ∈ A i)
      (eventually_nhds_prod hA x))

variable (hf : Tendsto f cofinite cofinite)

/-- Ungroup finite fibers. -/
def unfiber (hf : Tendsto f cofinite cofinite) (x : Q) : P :=
  ⟨fun i => x (f i) ⟨i, rfl⟩, (hf.eventually x.eventually).mono (fun i h => h ⟨i, rfl⟩)⟩

theorem unfiber_apply (x : Q) (i : ι) :
    unfiber f hf x i = x (f i) ⟨i, rfl⟩ := rfl

theorem continuous_unfiber [∀ i, TopologicalSpace (R i)] :
    Continuous (unfiber f hf : Q → P) :=
  mapAlong_continuous (fun k => (i : F k) → R i) R f hf (fun i x => x ⟨i, rfl⟩)
    (A₁ := fun k => {x | ∀ i : F k, x i ∈ A i}) (A₂ := A)
    (Eventually.of_forall (fun i _ hx => hx ⟨i, rfl⟩)) (fun _ => continuous_apply _)

@[simp] theorem unfiber_fiber (x : P) : unfiber f hf (fiber f x) = x := rfl

@[simp] theorem fiber_unfiber (x : Q) : fiber f (unfiber f hf x) = x := by
  refine DFunLike.ext _ _ fun k => funext ?_
  rintro ⟨i, rfl⟩
  rfl

/-- Grouping by finite fibers as a homeomorphism. -/
def fiberHomeo [∀ i, TopologicalSpace (R i)] (hf : Tendsto f cofinite cofinite)
    (hA : ∀ i, IsOpen (A i)) : P ≃ₜ Q where
  toFun := fiber f
  invFun := unfiber f hf
  left_inv := unfiber_fiber f hf
  right_inv := fiber_unfiber f hf
  continuous_toFun := continuous_fiber f hA
  continuous_invFun := continuous_unfiber f hf

end OAI.NumberTheory.Langlands.RestrictedProduct
