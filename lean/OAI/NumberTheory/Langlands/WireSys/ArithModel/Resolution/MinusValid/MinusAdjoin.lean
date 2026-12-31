module

public import OAI.NumberTheory.Langlands.ResolutionMinus
public import OAI.NumberTheory.Langlands.ResolutionLift

/-!
# Adjoining negative lines
-/

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.MinusValid

public noncomputable section

open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C}
  {M : S.ArithModel} {H K : M.Resolution} {J : Set M.R.UnitForm}

theorem d_eq (w : K.MinusValid J) (p : S.pred X) : K.d p = M.d p := by
  simpa only [w.realize_cut] using! (K.realize.d_cut w.cutExact (K.cut p)).symm

theorem adjoin [BasedLiftAPI false] [BasedTestAPI]
    (w : K.MinusValid J) (v : H.Valid false) :
    ∃ m : BasedMap H.F K.F, m.CutExact ∧
      ∀ ⦃X⦄ (p : S.pred X), m.cut (H.cut p) = K.cut p := by
  obtain ⟨m, hm⟩ := v.full.exists_lift_map v.generates K.toArithModel (by simp)
    (Emb.id S) (fun _ p _ => (w.d_eq p).trans (v.d_eq p).symm)
  refine ⟨m, BasedTestAPI.cutExact m v.generates ?_, hm⟩
  intro X q
  obtain ⟨p, rfl⟩ := v.full q
  rw [hm]
  exact (w.d_eq p).trans (v.d_eq p).symm

end

end OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.MinusValid
