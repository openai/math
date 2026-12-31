module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Sign
public import OAI.NumberTheory.Langlands.PaymentCollect
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
public import OAI.NumberTheory.Langlands.Euler.Chain
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg

/-!
# Transport of Euler readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open CategoryTheory DG Collapse Euler

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}

/-- Differential operator evaluated at zero. -/
def symbol (a : MvPolynomial ι ℂ) : Writer ι where
  toFun p := MvPolynomial.eval 0 (diff a p)
  map_add' := by intros; rw [map_add,map_add]
  map_smul' := by intros; rw [map_smul,eval_smul]; rfl

variable [Finite ι]

def promote (p : Route ι κ) (a : Writer ι) : Writer κ :=
  a.comp p.pull.toLinearMap

theorem promote_symbol [Finite κ] {p : Route ι κ} (hp : p 0 = 0)
    (a : MvPolynomial ι ℂ) :
    promote p (symbol a) = symbol (pushDir p.lin a) := by
  ext f
  change MvPolynomial.eval 0 (diff a (Euler.pull _ _ _)) = _
  rw [diff_pull,eval_pull,hp,map_zero,neg_zero,add_zero]
  rfl

theorem promote_id (a : Writer ι) : promote (.id ι) a = a := by
  ext f
  change a ((Route.id ι).pull _) = _
  refine congrArg a ?_
  refine MvPolynomial.funext fun z => ?_
  rw [← neg_neg z, Route.eval_pull]
  rfl

variable {V : Venue L} {W : Venue M} {p : Route ι κ}
    {F : V.C ⟶ W.C} {r : ℝ}

namespace Leg

variable (f : V.Leg W L (.id ι) p F r)
    (v : V.Staffed) (w : W.License L p)
include f v w

theorem writer (a : Writer ι) (X) :
    promote p a (W.P.χ (F.obj X)) = r • a (V.P.χ X) := by
  have e := v.bench.pull_χ w.bench w.safe
    (fun _ h => f (L.tube_subset_ctube h)) X
  exact (congrArg a e).trans (by rw [map_smul]; rfl)

theorem sign {m : Mark V.C} {n : Mark W.C} (b : m.BacksMap n F)
    {a : Writer ι} {q} (h : W.Sign n (promote p a) q) :
    V.Sign m a (F.collect r q) := by
  intro X k
  rw [DMap.collect_apply]
  have e := h _ (Mark.Backs.zero b k)
  rw [e]
  exact ((inv_smul_eq_iff₀ f.pos.ne').mpr (f.writer v w _ X))

end Leg
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
