module

public import OAI.NumberTheory.Langlands.GM.Common

/-!
# Rationality via automorphisms
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open Module

variable {k n : Type} [Field k] [Fintype n] [DecidableEq n]

def Fixes (E : Subfield k) (σ : k ≃+* k) : Prop :=
  ∀ x ∈ E, σ x = x

def Stable (E : Subfield k) (G : Subgroup (Gl n k)) : Prop :=
  ∀ σ, Fixes E σ → ∀ g ∈ G, glCongr σ g ∈ G

def Realizes (E : Subfield k) {G : Subgroup (Gl n k)} (V : FRep k G)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι k V) : Prop :=
  ∀ σ, Fixes E σ → ∀ x y : G, glCongr σ x.val = y.val →
    (V.toMatrix b x).map σ = V.toMatrix b y

def Model (E : Subfield k) {G : Subgroup (Gl n k)} (V : FRep k G) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b : Basis ι k V), Realizes E V b

variable {E F : Subfield k} {σ τ : k ≃+* k} {G : Subgroup (Gl n k)}

namespace Fixes

theorem mono (h : Fixes F σ) (hEF : E ≤ F) : Fixes E σ := fun x hx => h x (hEF hx)

theorem symm (h : Fixes E σ) : Fixes E σ.symm := by
  intro x hx
  apply σ.injective
  rw [σ.apply_symm_apply, h x hx]

theorem trans (h : Fixes E σ) (h' : Fixes E τ) : Fixes E (σ.trans τ) := by
  intro x hx
  rw [RingEquiv.trans_apply, h x hx, h' x hx]

theorem gl (h : Fixes E σ) {x : Gl n k} (hx : Over E x) : glCongr σ x = x :=
  Units.ext <| Matrix.ext fun i j => h _ (hx i j)

end Fixes

theorem Stable.mono (h : Stable E G) (hEF : E ≤ F) : Stable F G :=
  fun σ hσ => h σ (hσ.mono hEF)

theorem Stable.mem_iff (h : Stable E G) (hσ : Fixes E σ) {x : Gl n k} :
    glCongr σ x ∈ G ↔ x ∈ G := by
  refine ⟨fun hx => ?_, h σ hσ x⟩
  have hg := h _ hσ.symm _ hx
  rwa [← symm_glCongr, MulEquiv.symm_apply_apply] at hg

variable {V : FRep k G} {ι : Type} [Fintype ι] [DecidableEq ι] {b : Basis ι k V}

theorem Realizes.mono (h : Realizes E V b) (hEF : E ≤ F) : Realizes F V b :=
  fun σ hσ => h σ (hσ.mono hEF)

theorem Realizes.model (h : Realizes E V b) : Model E V := ⟨ι, _, _, b, h⟩

theorem Model.mono (h : Model E V) (hEF : E ≤ F) : Model F V := by
  obtain ⟨_,_,_,_,h⟩ := h
  exact (h.mono hEF).model

theorem realizes_taut : Realizes E (taut G) (Pi.basisFun ..) := by
  intro σ _ x y h
  rw [taut_toMatrix, taut_toMatrix]
  exact congrArg Units.val h

theorem Model.char (h : Model E V) (hσ : Fixes E σ) {x y : G}
    (hy : glCongr σ x.val = y.val) : σ (V.char x) = V.char y := by
  obtain ⟨_,_,_,b,h⟩ := h
  rw [V.char_eq_trace_toMatrix b, V.char_eq_trace_toMatrix b, ← h σ hσ x y hy]
  simp [Matrix.trace]

end OAI.NumberTheory.Langlands.GM
