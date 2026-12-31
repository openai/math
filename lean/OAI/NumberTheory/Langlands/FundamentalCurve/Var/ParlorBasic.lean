module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Book.Chart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Price
public import OAI.NumberTheory.Langlands.Degree.OptCharges

/-!
# Parlor

In one outer-limit room: all finite-book templates realized as actual
cuts. There are horizontal degrees charging as the voice price.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d : Machine D.P} {E F : N}
  {g : Gallery D} {V : Voice D} {ι κ : Type} [Fintype ι]


structure WindowPane (g : Gallery D) (ι : Type) (E : N) (L : Type) [Lattice L] [Ranked L] [BoundedOrder L] where
  view : ∀ {m : Machine D.P}, Book g ι m → Rule m E → L
  extend {m n : Machine D.P} {b : Book g ι m} {b' : Book g ι n} {i} :
    b.Into b' i → ∀ T, view b' (Rule.extend T i) = view b T
  rk_view {m : Machine D.P} (b : Book g ι m) {T} :
    D.Formula T → rk (view b T) = D.mass T b.X
  full {m : Machine D.P} (b : Book g ι m) : view b (Rule.full D.S m E) = ⊤
  bot {m : Machine D.P} (b : Book g ι m) : view b ⊥ = ⊥
  inf {m : Machine D.P} (b : Book g ι m) (T U) : view b (T ⊓ U) = view b T ⊓ view b U
  sup {m : Machine D.P} (b : Book g ι m) {T U} :
    D.Formula T → D.Formula U → view b (T ⊔ U) = view b T ⊔ view b U


variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Horizontal pressure with a list of charges. -/
def hm (φ : Degree L) (t : ℝ) (J : CutTilt L) := (φ + J.charges).capacity ⊤ t

structure WindowPane.Licensed (P : WindowPane g ι E L) (V : Voice D)
    (x : M.Probe ι) (φ : Degree L) : Prop where
  top : φ ⊤ = 0
  nonpos (u) : φ u ≤ 0
  price {m : Machine D.P} (b : Book g ι m) (t : ℝ) (J : CutTilt (Rule m E)) :
    J.Uses D.Formula →
      hm φ t (J.refMap (P.view b)) = V.price b.X (b.aim * M.col x) t J

structure Parlor (g : Gallery D) (V : Voice D) (ι : Type) [Fintype ι]
    (E : N) (L : Type) [CompleteLattice L] [Ranked L] [CutOK L]
    extends WindowPane g ι E L where
  total (x : M.Probe ι) : ∃ φ, toWindowPane.Licensed V x φ

namespace Parlor
variable (P : Parlor g V ι E L)

abbrev Hire (x : M.Probe ι) (φ : Degree L) := P.toWindowPane.Licensed V x φ

def main (x : M.Probe ι) := (P.total x).choose

lemma hires (x : M.Probe ι) : P.Hire x (P.main x) :=
  (P.total x).choose_spec

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
