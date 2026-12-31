module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ParlorBasic

/-!
Additional commonsense price axioms
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d s : Machine D.P} {E F G : N}

open scoped NNReal
namespace Voice
variable (V : Voice D) {A : Shape}

/-- Bids on any pulse are true horizontal capacities on some room,
divided by scene total. -/
structure Model (n : Machine D.P) (p : V.Air A) (f : A.pos ↪ n.A.pos) (E : N) where
  L : Type
  [lat : CompleteLattice L]
  [ranked : Ranked L]
  [ok : CutOK L]
  see : Sb (n.amb ⊗ₒ E) → L
  top : see ((D.S.rel n).tensor ⊤) = ⊤
  bot : see ⊥ = ⊥
  inf (u v) : see (u ⊓ v) = see u ⊓ see v
  rank {u} : D.Scope n u → rk (see u) = rk u
  φ : Degree L
  nonpos (u) : φ u ≤ 0
  zero : φ ⊤ = 0
  cost (t : ℝ) (J : CutTilt (Sb (n.amb ⊗ₒ E))) :
    V.bid n p f t J * D.S.total n = hm φ t (J.refMap see)

attribute [instance] Model.lat Model.ranked Model.ok

structure Regulated : Prop extends V.Audible where
  model {n : Machine D.P} {A : Shape} (hn : D.Green n) (p : V.Air A)
      (f : A.pos ↪ n.A.pos) (E : N) :
    Nonempty (V.Model n p f E)
  amp {n : Machine D.P} {A : Shape} (hn : D.Green n) (p : V.Air A)
      (f : A.pos ↪ n.A.pos) {E : N} (F : N)
      (t : ℝ) (J : CutTilt (Sb (n.amb ⊗ₒ E))) :
    J.Uses (D.Scope n) →
    V.bid n p f t (J.refMap (wing · (⊤ : Sb F))) = V.bid n p f t J * len N F
  /-- Positive scaling, allowing phase. -/
  scale (s : ℝ≥0) : 0 < s → ∃ u : M.Mat, u * star u = 1 ∧
    ∀ {m : Machine D.P} {E : N} {X}, D.Legal m X → ∀ z (t : ℝ) (J : CutTilt (Rule m E)),
      J.Uses D.Formula →
      V.price X (Real.sqrt s • (z * M.twin u)) (s * t) (J.rescale s) = s * V.price X z t J

end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
