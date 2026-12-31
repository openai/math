module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Fare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Rule.Algebra

/-!
# Using covariance mass
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

namespace Arc
variable (D) [SurfaceTheorem]

theorem surface : D.Surface := SurfaceTheorem.surface D

variable {D} {X : M.Sq m.A.pos} {T : Rule m E} {U : Rule m F}

theorem At.weight {i : m.Emb n} (hi : D.At i X) (hx : D.Legal m X) (ht : D.Formula T) :
    D.mass T X = T.weight D.S i :=
  D.surface.weight hx hi ht

theorem Legal.exists_at (hx : D.Legal m X) :
    ∃ n, ∃ i : m.Emb n, D.At i X :=
  D.surface.exists_at hx

theorem Legal.mass_extend {i : m.Emb n} {Y} (hy : D.Legal n Y) (h : D.Free i) (ht : D.Formula T) :
    D.mass (T.extend i) Y = D.mass T (Y.submatrix i.a i.a) := by
  obtain ⟨_, j, hj⟩ := hy.exists_at
  exact (hj.weight hy (Rule.Template.extend ht i)).trans
    ((hj.restrict h).weight (hy.restrict i) ht).symm

theorem Legal.mass_amplify (hx : D.Legal m X) (ht : D.Formula T) (V : Sb F) :
    D.mass (T.amplify V) X = D.mass T X * rk V := by
  obtain ⟨_, i, hi⟩ := hx.exists_at
  rw [hi.weight hx (Rule.Template.amplify ht _), hi.weight hx ht, Rule.weight_amplify]

theorem Legal.mass_push_iso (hx : D.Legal m X) (ht : D.Formula T) (u : IsoA E F) :
    D.mass (T.push u.hom) X = D.mass T X := by
  obtain ⟨n, i, hi⟩ := hx.exists_at
  rw [hi.weight hx (Rule.Template.push ht _), hi.weight hx ht]
  exact congrArg (· / _) (rk_iso ((IsoA.refl n.amb).tensor u) _)

theorem Legal.mass_sort (hx : D.Legal m X) (ht : D.Formula T) (hu : D.Formula U)
    (f : Mor E F) :
    D.mass (Rule.sortLo f T U) X + D.mass (Rule.sortHi f T U) X =
      D.mass T X + D.mass U X := by
  obtain ⟨_, i, hi⟩ := hx.exists_at
  rw [hi.weight hx (Rule.Template.sortLo ht hu _), hi.weight hx (Rule.Template.sortHi ht hu _),
    hi.weight hx ht, hi.weight hx hu, Rule.weight_sort]

theorem Legal.sort_le (hx : D.Legal m X) {Y} (hy : D.Legal m Y) (p : M.PSD (Y-X))
    (ht : D.Formula T) (hu : D.Formula U) (f : Mor E F) :
    D.mass (Rule.sortLo f T U) X - D.mass (Rule.sortLo f T U) Y ≤
      (D.mass T X - D.mass T Y) + (D.mass U X - D.mass U Y) := by
  linarith [D.surface.anti (Rule.Template.sortHi ht hu f) hx hy p,
    hx.mass_sort ht hu f, hy.mass_sort ht hu f]

theorem Legal.mass_link (hx : D.Legal m X) (c : Loom D.P m.A) :
    D.mass (Rule.link D.S m c) X = D.L.fare c X := by
  obtain ⟨_, i, hi⟩ := hx.exists_at
  rw [hi.weight hx (Rule.Template.link D.scene m c), Rule.weight, Rule.link, Scene.rk_link,
    D.total_take _ _ hi.green, hi.cov, mul_div_cancel_left₀ _ (D.jewel.positive hi.green).ne']

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
