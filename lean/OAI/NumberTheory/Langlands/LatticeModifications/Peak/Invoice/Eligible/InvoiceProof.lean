module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Invoice.InvoicePoly
import OAI.NumberTheory.Langlands.LatticeModifications.Register.Valid.ReadPull
import OAI.NumberTheory.Langlands.LatticeModifications.Register.Valid.ReadDegree

/-!
# Invoices: restriction and annihilation
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Lab MvPolynomial

namespace Invoice.Eligible

variable {σ τ : Type} {L : Lab σ} {M : Lab τ} {d : Direction L} {e : Direction M}
  {R : Register d} {S : Register e} {n m : ℕ} {T U : Tariff} {p : Invoice d}
  (i : p.Eligible)

include i

lemma pay_pull (h : R.Valid n T) (v : S.Valid m U) (g : d.desk.Hom e.desk)
    (f : S.home.C.Obj → R.home.C.Obj) (x : e.desk.ι → ℂ)
    (add : ∀ ⦃A B C⦄, S.home.C.triCat.ext A B C → R.home.C.triCat.ext (f A) (f B) (f C))
    (back : ∀ ⦃w Y⦄, S.sp (g.depth w) Y → R.sp w (f Y))
    (chi : ∀ Y, R.home.P.χ (f Y) = Euler.pull x g.route.lin (S.home.P.χ Y))
    (X) :
    p.read (fun s => R.pay s (f X)) = eval x (p.posted g S X) := by
  rw [eval_posted]
  unfold Invoice.read
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only
  rw [Register.pay,h.read_pull v g f x add back chi (i j hj).sound,
    Euler.eval_pull,map_zero,add_zero]

lemma degree (v : S.Valid m U) (g : d.desk.Hom e.desk) (X) :
    (p.posted g S X).totalDegree ≤ m :=
  totalDegree_finsetSum_le fun j hj =>
    (totalDegree_smul_le _ _).trans (v.degree_read (g.sound (i j hj).sound) _)

lemma vanish (v : S.Valid m U) (g : d.desk.Hom e.desk) (X)
    {a} (z : e.desk.ZeroOn [e.desk.top] a) :
    Euler.diff a (p.posted g S X) = 0 := by
  rw [posted,map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [map_smul,v.zero_read (g.sound (i j hj).sound) z,smul_zero]

end Invoice.Eligible
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
