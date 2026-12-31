module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport.Corr
public import OAI.NumberTheory.Langlands.FlathBasic

/-! Local components under transport. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport

open _root_.NumberField

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]


open MGL

variable {n : ℕ} (e : F ≃+* E) {v : Place F} {w : Place E} (h : w.restrict e = v)

include h in
theorem swap : v.restrict e.symm = w := by
  rw [← h, ← Place.restrict_comp, RingEquiv.comp_symm, Place.restrict_id]

@[expose]
def atLoc : ContinuousRingEquiv v.Comp w.Comp where
  __ := Place.congr e h
  continuous_toFun := Place.continuous_map _ h
  continuous_invFun := Place.continuous_map _ (swap e h)

private lemma eval_ad (g : MGL n (Adele F)) :
    eval w ((ad e).mgl g) = (atLoc e h).mgl (eval v g) :=
  Matrix.GeneralLinearGroup.ext fun i j ↦ Adele.map_apply (e : F →+* E) h (g.val i j)

private lemma sing (g : MGL n v.Comp) :
    (ad e).mgl (single v g) = single w ((atLoc e h).mgl g) := by
  apply ext_eval; intro u
  by_cases hu : u = w
  · subst u
    rw [eval_ad _ h,eval_single,eval_single]
  · have ne : u.restrict e ≠ v := fun t ↦ hu ((swap e t).symm.trans (swap e h))
    rw [eval_ad _ rfl,eval_single_of_ne hu,eval_single_of_ne ne,map_one]

theorem loc_move [NeZero n] [HasFlath] (π : UCusp F n) :
    (move e π).loc w = pull (atLoc e h).symm.mgl (π.loc v) := by
  let α := (atLoc e h).symm.mgl (n := n)
  symm
  apply (move e π).base.eq_loc_of_contains
  refine HilbRep.Contains.of_left_iso ?_ (move_iso e π)
  refine HilbRep.Contains.of_right_iso ?_ (pull_iso α (π.loc v))
  obtain ⟨L,t⟩ := π.base.contains_loc v
  refine ⟨L, fun g x ↦ ?_⟩
  change L ((π.loc v).rep.ρ (α g) x) = π.base.rep.ρ ((ad e.symm).mgl (single w g)) (L x)
  rw [sing _ (swap e h)]
  exact t (α g) x

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport
