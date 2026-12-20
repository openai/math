module

public import OAI.NumberTheory.RankCircuits.XL.Auto.PathLoop

/-!
# From parabolic characters to symbols
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

open scoped OnePoint

namespace Par

variable {W : Type*} [AddCommGroup W] {N : ℕ} {f : QG → W} (p : Par N f)
include p

lemma mono {M : ℕ} (le : GammaQ M ≤ GammaQ N) : Par M f where
  mul _ hx _ hy := p.mul _ (le hx) _ (le hy)
  vanishes _ hx := p.vanishes _ (le hx)

lemma eq_of_smul {γ δ : QG} (h : γ ∈ GammaQ N) (k : δ ∈ GammaQ N) (x : P)
    (e : γ • x = δ • x) : f γ = f δ := by
  have m := (GammaQ N).mul_mem ((GammaQ N).inv_mem h) k
  have z := p.vanishes _ m x (by rw [mul_smul, ← e, inv_smul_smul])
  simpa [z] using (p.mul _ h _ m).symm

lemma affine : ∃ u : P → W, ∀ γ ∈ GammaQ N, ∀ x, u (γ • x) = f γ + u x := by
  let r := Quotient.mk (MulAction.orbitRel (GammaQ N) P)
  have (x : P) : ∃ γ ∈ GammaQ N, γ • (r x).out = x := by
    obtain ⟨γ,e⟩ := Quotient.exact (r x).out_eq.symm
    exact ⟨_,γ.property,e⟩
  choose a m e using this
  refine ⟨fun x => f (a x), fun γ h x => ?_⟩
  have eq : r (γ • x) = r x := Quotient.sound ⟨⟨γ,h⟩,rfl⟩
  rw [← p.mul _ h _ (m x)]
  apply p.eq_of_smul (m _) ((GammaQ N).mul_mem h (m x)) (r (γ • x)).out
  rw [e,mul_smul,eq,e]

omit p in
lemma paths_fixed (u : P → W)
    (law : ∀ γ ∈ GammaQ N, ∀ x, u (γ • x) = f γ + u x)
    (γ : QG) (h : γ ∈ GammaQ N) :
    γ • Paths.of u = Paths.of u := by
  refine Paths.ext fun x y => ?_
  simp [Paths.shift_apply, law _ ((GammaQ N).inv_mem h)]

lemma paths : ∃ F : Paths W,
    (∀ γ ∈ GammaQ N, γ • F = F) ∧ (∀ γ ∈ GammaQ N, f γ = F.loop γ) := by
  obtain ⟨u,law⟩ := p.affine
  exact ⟨_,paths_fixed u law,fun γ h => by simp [Paths.loop,law γ h]⟩

lemma extend (ok : P → Prop) (u : P → W)
    (inv : ∀ γ ∈ GammaQ N, ∀ x, ok (γ • x) ↔ ok x)
    (law : ∀ γ ∈ GammaQ N, ∀ x, ok x → u (γ • x) = f γ + u x) :
    ∃ F : Paths W,
      (∀ γ ∈ GammaQ N, γ • F = F) ∧
      ∀ x y, ok x → ok y → F x y = u y - u x := by
  classical
  obtain ⟨v,h⟩ := p.affine
  let w x := if ok x then u x else v x
  refine ⟨_,paths_fixed (f := f) w ?_, fun x y hx hy => by simp [w,hx,hy]⟩
  intro γ m x
  simp only [w,inv γ m]
  split
  · exact law _ m x ‹_›
  · exact h _ m x

end Par

end OAI.NumberTheory.RankCircuits.XL.Auto
