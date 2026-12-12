module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps

/-!
# Consequences of comparison for pullback maps

Detect injectivity etc. of pullback on de Rham cohomology
using rational Betti cohomology (and conversely).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.Cell
open Geo

variable {K : Type} [Field K]

private lemma simultaneous {M M' N N' I : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']
    [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N']
    {σ : K →+* ℂ} {φ : M → N} {φ' : M' → N'}
    {a : I → M →ₗ[K] M'} {b : I → N →ₗ[ℂ] N'}
    (h : IsBC σ φ) (h' : IsBC σ φ')
    (sq : ∀ j x, b j (φ x) = φ' (a j x)) (j : I) :
    (Injective (b j) ↔ Injective (a j)) ∧
    (Function.Surjective (b j) ↔ Function.Surjective (a j)) ∧
    ∀ k, (b j = b k ↔ a j = a k) := by
  refine ⟨IsBC.map_injective_iff (f := h.linearMap) (g := h'.linearMap) h h' (sq j),
    IsBC.map_surjective_iff (f := h.linearMap) (g := h'.linearMap) h h' (sq j), fun k => ?_⟩
  constructor
  · intro e
    ext x
    apply h'.field_injective
    rw [← sq, ← sq, e]
  · intro e
    exact h.ext fun x => by rw [sq,sq,e]

section
variable [Comparison] {X Y : Cell (SchFT K)} (s : K →+* ℂ) (i : ℤ)

private lemma simultaneousDB (f : X ⟶ Y) :
    (Injective (pullD i f) ↔ Injective (pullB (Sp.pt s) ℚ i f)) ∧
    (Function.Surjective (pullD i f) ↔ Function.Surjective (pullB (Sp.pt s) ℚ i f)) ∧
    ∀ g, (pullD i f = pullD i g ↔ pullB (Sp.pt s) ℚ i f = pullB (Sp.pt s) ℚ i g) := by
  have u := simultaneous (a := pullD i) (b := pullB (Sp.pt s) ℂ i)
    (Y.isBC_period s i) (X.isBC_period s i)
    (fun g x => (period_pullD s i g x).symm) f
  have v := simultaneous (a := pullB (Sp.pt s) ℚ i) (b := pullB (Sp.pt s) ℂ i)
    (Y.isBaseChange_castB (Sp.pt s) i ℚ ℂ).isBC
    (X.isBaseChange_castB (Sp.pt s) i ℚ ℂ).isBC
    (fun g x => by simp only [castB_apply, pullB, postS_pullS]) f
  exact ⟨u.1.symm.trans v.1, u.2.1.symm.trans v.2.1, fun g => (u.2.2 g).symm.trans (v.2.2 g)⟩

lemma pullD_injective_iff (f : X ⟶ Y) :
    Injective (pullD i f) ↔ Injective (pullB (Sp.pt s) ℚ i f) :=
  (simultaneousDB s i f).1

lemma pullD_surjective_iff (f : X ⟶ Y) :
    Function.Surjective (pullD i f) ↔ Function.Surjective (pullB (Sp.pt s) ℚ i f) :=
  (simultaneousDB s i f).2.1

lemma pullD_bijective_iff (f : X ⟶ Y) :
    Bijective (pullD i f) ↔ Bijective (pullB (Sp.pt s) ℚ i f) :=
  and_congr (pullD_injective_iff s i f) (pullD_surjective_iff s i f)

lemma pullD_eq_iff (f g : X ⟶ Y) :
    pullD i f = pullD i g ↔ pullB (Sp.pt s) ℚ i f = pullB (Sp.pt s) ℚ i g :=
  (simultaneousDB s i f).2.2 g

end

end OAI.NumberTheory.Transcendence.Cell
