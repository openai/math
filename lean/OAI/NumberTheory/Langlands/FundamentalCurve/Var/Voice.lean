module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Surface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Folio
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Voice

A capacity (price pressure) evaluated on a green machine fitted with
a query, against external targets. Normalized by scene total. This is
later realized arithmetically using Radar. Here we isolate just two
laws needed for query independence.

* At every effective width we can buy a probe plug whose masked rank
  gives pressure (assuming query enabled).
* We can combine queries on two sets of anchors, with unchanged
  normalized pressure on placing side by side (when template targets
  affect just one side).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

open scoped NNReal
variable {B C : Shape}

namespace ModeAlg

/-- Matrix query energy seen in a covariance. -/
def var (M : ModeAlg) {ι : Type} [Fintype ι] (X : M.Sq ι) (q : M.Rect ι Unit) : M.Sq Unit :=
  M.sandwich qᴴ X

def rent (M : ModeAlg) (H : M.Sq Unit) : ℝ := M.a * M.tr H

/-- Compress covariance from interface plus query anchors,
keeping the interface anchors and the actual query. -/
def see (M : ModeAlg) {ι κ : Type} [Fintype κ] (Y : M.Sq (ι ⊕ κ)) (q : M.Rect κ Unit) :=
  M.attach Y.toBlocks₁₁ (Y.toBlocks₁₂ * q) (M.var Y.toBlocks₂₂ q)

end ModeAlg

variable (D)

/-- Amounts are **normalized** per total. Calls evaluated at t in
the model already recentered by the variance cost. -/
structure Voice where
  Air : Shape → Type
  col {A : Shape} : Air A → M.Rect A.pos Unit
  live {A : Shape} : Air A → Bool
  bid (m : Machine D.P) {A : Shape} (p : Air A) (f : A.pos ↪ m.A.pos)
    {E : N} (t : ℝ) (J : CutTilt (Sb (m.amb ⊗ₒ E))) : ℝ

namespace Arc

abbrev Scope (m : Machine D.P) {E : N} (U : Sb (m.amb ⊗ₒ E)) :=
  U ≤ (D.S.rel m).tensor ⊤

def cost (m : Machine D.P) (q : M.Rect A.pos Unit) (f : A.pos ↪ m.A.pos) :=
  M.rent (M.var ((D.L.cov m).submatrix f f) q)

end Arc

variable {D}

namespace Voice

variable (V : Voice D)

/-- Report at an old list of template targets. -/
def report (i : m.Emb n) (p : V.Air A) (f : A.pos ↪ n.A.pos)
    (t : ℝ) (J : CutTilt (Rule m E)) :=
  V.bid n p f t (J.refMap (fun T => T n i))

/-- Plug x (with payout w) computes this voice on p at effective
width k, so after variance it prices k−cost. -/
structure Sale (p : V.Air A) (k w : ℝ) (x : Plug D.P A) : Prop where
  individual : D.L.spread x.stamp = false
  query : D.L.query x = V.col p
  width : 1 + M.a * D.L.charge x.stamp = k
  payout : len N x.cash = w
  quote {m : Machine D.P} {E : N} (f : A.pos ↪ m.A.pos)
      (J : Folio (Sb (m.amb ⊗ₒ E))) :
    D.Green m → (∀ j ∈ J, D.Scope m j.2) → J.Fits w →
    V.bid m p f (k - D.cost m (V.col p) f) J.fees =
      rk (D.L.run D.S m (x.plug f) J) / D.S.total m

structure Joint (p : V.Air A) (q : V.Air B) (r : V.Air (A.pair B)) : Prop where
  col : V.col r = fromRows (V.col p) (V.col q)
  live : V.live r = true
  left {m n d : Machine D.P} {E : N} (f : A.pos ↪ n.A.pos) (g : B.pos ↪ d.A.pos)
      (t : ℝ) (J : CutTilt (Rule m E)) (i : m.Emb n) :
    D.Green n → D.Green d → J.Uses D.Formula →
    V.report (i.trans (.left n d)) r (f.sumMap g) t J = V.report i p f t J
  right {m n d : Machine D.P} {E : N} (f : A.pos ↪ n.A.pos) (g : B.pos ↪ d.A.pos)
      (t : ℝ) (J : CutTilt (Rule m E)) (i : m.Emb d) :
    D.Green n → D.Green d → J.Uses D.Formula →
    V.report (i.trans (.right n d)) r (f.sumMap g) t J = V.report i q g t J

structure Audible : Prop where
  key : ∃ p : V.Air .leaf, V.live p = true ∧ V.col p = M.eye _
  sale {A : Shape} (p : V.Air A) (k w : ℝ) : V.live p = true → k ≤ w → 0 < w →
    ∃ x, V.Sale p k w x
  joint {A B : Shape} (p : V.Air A) (q : V.Air B) : V.live q = true → ∃ r, V.Joint p q r

end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
