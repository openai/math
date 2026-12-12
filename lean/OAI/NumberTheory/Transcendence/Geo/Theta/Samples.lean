module

public import OAI.NumberTheory.Transcendence.Geo.Theta.Embedding
public import OAI.NumberTheory.Transcendence.Geo.Proj.Interpolation
import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Torsion sample criteria and interpolation of theta functions

Polynomials in the powered theta coordinates give automorphic sections.
When covering all such sections in degree `D`, finitely many torsion
samples suffice to detect vanishing, and one can simultaneously require
them to be free for interpolation. See also stability in Embedding.lean.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Theta

open Exponential.Siegel Filter Matrix Topology
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {τ : Mat g}


namespace Power

variable {P : Power g} {D : ℕ} {S : Finset (Rational g)}

open MvPolynomial

lemma eval_scale {ι k : Type*} [CommSemiring k] {p : MvPolynomial ι k}
    (hp : p.IsHomogeneous D) (c) (v) :
    p.eval ((c : k) • v) = c ^ D * p.eval v :=
  AlgebraicGeometry.PSpace.hom_eval_scale hp _ _ _ (by simp) (by simp)

lemma Good.poly_section (h : P.Good τ) {p : MvPolynomial P.K ℂ}
    (hp : p.IsHomogeneous D) :
    P.Section τ D (fun z => p.eval (P.F τ z)) where
  analytic z := by
    simpa only [aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial (h.analytic_coord z) p
  shift z n := by rw [P.F_add_per h.siegel, eval_scale hp]

lemma eval_G (h : IsSiegel τ) {p : MvPolynomial P.K ℂ}
    (hp : p.IsHomogeneous D) (x) :
    p.eval (P.G τ x) = P.gauge τ x ^ D * p.eval (P.F τ (tors τ x)) := by
  rw [P.G_eq h, eval_scale hp]

lemma Detects.eval_zero (hd : P.Detects τ D S) (h : P.Good τ)
    {p : MvPolynomial P.K ℂ} (hp : p.IsHomogeneous D) (hz : ∀ x ∈ S, p.eval (P.G τ x) = 0)
    (z) : p.eval (P.F τ z) = 0 :=
  hd _ (h.poly_section hp) (fun x hx =>
    (mul_eq_zero.mp ((eval_G h.siegel hp x).symm.trans (hz x hx))).resolve_left
      (pow_ne_zero _ (P.gauge_ne _ _))) z

structure Grid (P : Power g) (τ : Mat g) (D : ℕ) (S : Finset (Rational g)) : Prop where
  good : P.Good τ
  detects : P.Detects τ D S
  free : FreeSamples D (fun x : S => P.G τ x)

lemma Good.exists_grid (h : P.Good τ)
    (he : ∀ f, P.Section τ D f → ∃ p : MvPolynomial P.K ℂ, p.IsHomogeneous D ∧
      ∀ z, f z = p.eval (P.F τ z)) :
    ∃ S, P.Grid τ D S := by
  obtain ⟨S,hf,hs⟩ := exists_freeSamples D (P.G τ)
  refine ⟨S,h,fun f ha hz => ?_,hf⟩
  obtain ⟨p,hp,hp'⟩ := he f ha
  have heq (x) : p.eval (P.G τ x) = P.gauge τ x ^ D * f (tors τ x) := by
    rw [hp', eval_G h.siegel hp]
  have hz' := hs p hp fun x hx => by rw [heq,hz x hx,mul_zero]
  exact congrFun ((dense_tors h.siegel).equalizer ha.continuous continuous_zero (funext fun x =>
    (mul_eq_zero.mp ((heq x).symm.trans (hz' x))).resolve_left (pow_ne_zero _ (P.gauge_ne _ _))))

variable {R : Type} [CommRing R]

lemma Grid.freeSamples (h : P.Grid τ D S) (φ : R →+* ℂ) (v : S → P.K → R)
    (hv : ∀ x : S, φ ∘ v x = P.G τ x) :
    FreeSamples D (fun x => φ ∘ v x) :=
  (funext hv).symm ▸ h.free

lemma Detects.lagrange (hd : P.Detects τ D S) (h : P.Good τ)
    (φ : R →+* ℂ) (v : S → P.K → R)
    (hv : ∀ x : S, φ ∘ v x = P.G τ x)
    (c : R) (p : S → MvPolynomial P.K R)
    (hp : ∀ x, (p x).IsHomogeneous D)
    (he : ∀ x y, (p x).eval (v y) = if x = y then c else 0) :
    P.Lagrange τ D S (φ c) (fun x z => ((p x).map φ).eval (P.F τ z)) where
  good := h
  detects := hd
  isSection x := h.poly_section ((hp x).map φ)
  delta x y := by
    rw [← eval_G h.siegel ((hp x).map φ), ← hv, ← map_eval, he, apply_ite φ, map_zero]

lemma G_mem (P : Power g) (ha : IsArithmetic τ) (x a) : P.G τ x a ∈ qbar :=
  pow_mem (mul_mem (charFactor_mem ..) (ha ..)) _

end Power
end OAI.NumberTheory.Transcendence.Theta
