module

public import OAI.NumberTheory.Langlands.LatticeModifications.Register.Register
import OAI.NumberTheory.Langlands.LatticeModifications.Register.Valid.ReadOps
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Read
import OAI.NumberTheory.Langlands.Euler.Degree

/-!
# Bounds and annihilators of read polynomials
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open MvPolynomial


namespace Register.Valid
variable {σ : Type} {L : Lab σ} {d : Direction L} {R : Register d} {D : ℕ} {T : Tariff}
  (h : R.Valid D T) {s : d.desk.Script}
include h

lemma degree_read (hs : d.desk.Sound s) (X) : (R.read s X).totalDegree ≤ D := by
  refine Finset.sup_le fun i hi => ?_
  by_contra bad
  apply mem_support_iff.mp hi
  refine h.zero_of_piece (lcoeff ℂ i).toAddMonoidHom hs (fun _ a _ Y => ?_) X
  change AddMonoidAlgebra.coeff _ i = 0
  by_contra hi'
  exact bad (Finset.sup_le_iff.mp
    ((Euler.totalDegree_diff_le a _).trans (h.bench.degree Y)) i (mem_support_iff.mpr hi'))

lemma zero_chi {a} (i : d.desk.ZeroOn [d.desk.top] a) (X) :
    Euler.diff a (R.home.P.χ X) = 0 :=
  h.laws.zeroOn i X ⟨h.top X,trivial⟩

lemma zero_read (hs : d.desk.Sound s) {a} (i : d.desk.ZeroOn [d.desk.top] a) (X) :
    Euler.diff a (R.read s X) = 0 := by
  refine h.zero_of_piece (Euler.diff a).toAddMonoidHom hs (fun _ p _ Y => ?_) X
  change Euler.diff a _ = 0
  rw [Euler.diff_comm,h.zero_chi i,map_zero]

end Register.Valid
end OAI.NumberTheory.Langlands.LatticeModifications
