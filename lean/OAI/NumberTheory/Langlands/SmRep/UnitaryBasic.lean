module

public import OAI.NumberTheory.Langlands.SmRep.Twists
public import OAI.NumberTheory.Langlands.HeckeDefs
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Unitarizability: permanence properties
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

open Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {π σ : SmRep G}

lemma Unitarizable.of_injective (h : σ.Unitarizable)
    (f : π.Hom σ) (hf : Function.Injective f) : π.Unitarizable := by
  obtain ⟨c, hc⟩ := h
  let c' : InnerProductSpace.Core ℂ π :=
    { inner := fun x y => c.inner (f x) (f y)
      conj_inner_symm := fun _ _ => c.conj_inner_symm _ _
      re_inner_nonneg := fun _ => c.re_inner_nonneg _
      add_left := by intro x y z; rw [map_add]; exact c.add_left _ _ _
      smul_left := by intro x y r; rw [map_smul]; exact c.smul_left _ _ _
      definite := by
        intro x hx
        apply hf
        rw [map_zero]
        exact c.definite _ hx }
  refine ⟨c', ?_⟩
  intro g x y
  change c.inner (f _) (f _) = _
  rw [f.comm, f.comm, hc]
  rfl

lemma IsIso.unitarizable_iff (h : π.IsIso σ) : π.Unitarizable ↔ σ.Unitarizable := by
  obtain ⟨e⟩ := h
  exact ⟨fun h => h.of_injective e.symm.toHom e.symm.injective,
         fun h => h.of_injective e.toHom e.injective⟩

lemma Iso.unitarizable_iff (e : π.Iso σ) : π.Unitarizable ↔ σ.Unitarizable :=
  e.isIso.unitarizable_iff

lemma Unitarizable.sub (h : π.Unitarizable) (S : π.Sub) : (π.sub S).Unitarizable :=
  h.of_injective S.incl S.ses.injective

lemma Unitarizable.pull (h : π.Unitarizable) (f : H →ₜ* G) : (π.pull f).Unitarizable := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun g => hc _⟩

variable (G) in
lemma unitarizable_trivial : (trivial G ℂ).Unitarizable :=
  ⟨InnerProductSpace.toCore (E := ℂ), fun _ _ _ => rfl⟩

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
variable {χ : G →ₜ* ℂˣ}

lemma Unitarizable.twist (h : π.Unitarizable) (hχ : χ.IsUnitary) :
    (π.twist χ).Unitarizable := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  intro g x y
  change c.inner ((χ g : ℂ) • π.ρ g x) ((χ g : ℂ) • π.ρ g y) = c.inner x y
  have hright (x y : π) (z : ℂ) : c.inner x (z • y) = z * c.inner x y :=
    InnerProductSpace.Core.inner_smul_right x y
  rw [c.smul_left, hright, hc, ← mul_assoc, Complex.conj_mul', hχ]
  simp

lemma unitarizable_char (hχ : χ.IsUnitary) : (char χ).Unitarizable :=
  (unitarizable_trivial G).twist hχ

end OAI.NumberTheory.Langlands.SmRep
