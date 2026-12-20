module

public import OAI.NumberTheory.ShaAV.Projectivize.Chart
public import OAI.NumberTheory.ShaAV.Projectivize.Box
public import OAI.NumberTheory.ShaAV.PV.Basic

/-!
# Projective coordinate data

An intermediary in the construction. We will infer closed image, irreducibility,
regularity of operations, once we have coordinates going in both directions.
-/

public section

namespace SAV.Projectivize.Chart

open MvPolynomial

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

structure Coordinates (B : Chart G) where
  I : Type
  [fin : Fintype I]
  [ord : LinearOrder I]
  e : G → I → ℂ
  norm (x) : PV.Normalized (e x)
  equivariant {σ : ℂ ≃+* ℂ} {g : G ≃+ G} :
    B.Compatible σ g → ∀ x, e (g x) = σ ∘ e x
  inj : Function.Injective e
  /-- Giving the projective embedding via chart polynomials. -/
  panel (x a) : x+a ∈ B.U → ∃ P : I → MvPolynomial B.ι ℂ,
    (fun i => eval (B.c (x+a)) (P i)) ≠ 0 ∧
    ∀ y, y+a ∈ B.U → Cross (e y) (fun i => eval (B.c (y+a)) (P i))
  /-- Conversely, recovering chart coordinates. -/
  decode (x) : ∃ a, x+a ∈ B.U ∧ ∀ i, ∃ p q : MvPolynomial I ℂ,
    eval (e x) q ≠ 0 ∧
    ∀ y, y+a ∈ B.U → ∀ c : ℂ, eval (c • e y) q * B.c (y+a) i = eval (c • e y) p

attribute [instance] Coordinates.fin Coordinates.ord

end SAV.Projectivize.Chart
