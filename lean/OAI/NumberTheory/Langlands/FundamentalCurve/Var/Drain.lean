module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ParlorBasic

/-!
# Passive-factor absorption

Any external coefficient can be absorbed on a finite Book, preserving
germs and all prices.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d s : Machine D.P} {E F G : N}
variable {ι : Type} [Fintype ι] {g : Gallery D} {V : Voice D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {P : Parlor g V ι E L}

/-- Drain a positive coefficient into the apparatus. -/
structure Drain (P : Parlor g V ι E L) (b : Book g ι m) (F : N) where
  view : Rule m (E ⊗ₒ F) → L
  pos : 0 < len N F
  germ {T} : D.Formula T →
    ∃ n, ∃ a : Book g ι n, ∃ U, D.Formula U ∧ P.view a U = view T ∧
      ∀ Z, D.Legal m (b.swing Z) →
        D.mass U (a.swing Z) * len N F = D.mass T (b.swing Z)
  inf {T U} : D.Formula T → D.Formula U → view (T ⊓ U) = view T ⊓ view U
  amp {T} : D.Formula T → view (T.amplify ⊤) = P.view b T
  price {x φ} : P.Hire x φ → ∀ t J, J.Uses D.Formula →
    hm φ t (J.refMap view) * len N F = V.price b.X (b.aim * M.col x) t J

namespace Drain
variable {b : Book g ι m} (r : Drain P b F)

lemma rank {T} (ht : D.Formula T) : rk (r.view T) * len N F = D.mass T b.X := by
  obtain ⟨n,a,U,hu,e,h⟩ := r.germ ht
  rw [← e, P.rk_view a hu]
  simpa only [Book.swing_zero] using h 0 (by rw [Book.swing_zero]; exact b.legal)

end Drain

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
