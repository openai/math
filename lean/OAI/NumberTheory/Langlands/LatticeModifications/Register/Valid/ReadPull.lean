module

public import OAI.NumberTheory.Langlands.LatticeModifications.Register.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Hom
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Read
import OAI.NumberTheory.Langlands.Euler.Chain

/-!
# Reading along a slot

Polynomial equality from Euler-polynomial agreement along an
affine restriction and the backwards support condition. No
assumption about slot prices.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab DG


namespace Register.Valid

variable {σ τ : Type} {L : Lab σ} {M : Lab τ} {d : Direction L} {e : Direction M}
  {R : Register d} {S : Register e} {n m : ℕ} {T U : Tariff}

lemma read_pull (h : R.Valid n T) (v : S.Valid m U) (g : d.desk.Hom e.desk)
    (f : S.home.C.Obj → R.home.C.Obj) (x : e.desk.ι → ℂ)
    (add : ∀ ⦃A B C⦄, S.home.C.triCat.ext A B C → R.home.C.triCat.ext (f A) (f B) (f C))
    (back : ∀ ⦃w Y⦄, S.sp (g.depth w) Y → R.sp w (f Y))
    (chi : ∀ Y, R.home.P.χ (f Y) = Euler.pull x g.route.lin (S.home.P.χ Y))
    {s} (hs : d.desk.Sound s) (X) :
    R.read s (f X) = Euler.pull x g.route.lin (S.read (g.script s) X) := by
  have gs := g.sound hs
  refine v.laws.by_cases (q := fun A => R.read s (f A))
    (f := fun A => Euler.pull x g.route.lin (S.read (g.script s) A))
    (r := [e.desk.top]) gs (by simp) ?_ ?_ ?_ X ⟨v.top X,trivial⟩
  · exact fun _ _ _ _ _ _ t => h.charge_read hs (add t)
  · intro _ _ _ _ _ _ t
    dsimp only
    rw [v.charge_read gs t,map_add]
  · intro _ _ i Y hy
    obtain ⟨w,a,j,rfl,rfl⟩ := g.mem_script.mp i
    rw [(h.reads hs).piece j _ (back hy.1), (v.reads gs).piece i _ hy.1,chi,Euler.diff_pull]
    rfl

end Register.Valid
end OAI.NumberTheory.Langlands.LatticeModifications
