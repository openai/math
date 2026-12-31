module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineLift
public import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineSend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-! Line resolutions and their comparisons -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open ArithmeticIntersections Arith

variable {ι κ : Type} {C : Ac.{0}} [Tensor C] {S T : WireSys C} {X : C}

/-- Degree on expression cuts in a model. -/
def lineDegree (M : S.ArithModel) (l : ι → M.R.UnitForm)
    (e : LineExpr ι X) (p : S.pred X) : EReal :=
  (e.eval M.F.toAF l).d (M.cut p)

variable {M : S.ArithModel} {N : T.ArithModel}
    {l : ι → M.R.UnitForm} {H : M.LineResolution ι}

namespace LineResolution.LineValid

/-- Any labeling in the resolution. -/
theorem lineDegree_any (v : H.LineValid l)
    {a : κ → H.R.UnitForm} {b : κ → M.R.UnitForm}
    (hab : ∀ i, H.realize.unitForm (a i) = b i)
    (e : LineExpr κ X) (p : S.pred X) :
    H.lineDegree a e p = M.lineDegree b e p := by
  rw [lineDegree, ← H.realize.d_sendForm v.cutExact, v.realize_cut,
    H.realize.sendForm_line hab]
  rfl

theorem lineDegree_eq (v : H.LineValid l) (e : LineExpr ι X) (p : S.pred X) :
    H.lineDegree H.line e p = M.lineDegree l e p :=
  v.lineDegree_any v.realize_line e p

variable [LineLiftAPI]

theorem lift_target (v : H.LineValid l) (N : T.ArithModel)
    (f : S.Emb T) (b : ι → N.R.UnitForm) {a : ℝ}
    (hd : ∀ ⦃X⦄ (e : LineExpr ι X) (p : S.pred X), M.lineDegree l e p ≠ ⊥ →
      N.lineDegree b e (f p) = ↑a * M.lineDegree l e p) :
    ∃ m : BasedTMap H.F N.F, H.Lifts N f m ∧
      (∀ i, m.unitForm (H.line i) = b i) ∧ m.Affine a 0 := by
  have ha : LineExpr.Scales H.F.toAF N.F.toAF
      (v.full.inducedEmb N f).toHom H.line b a := by
    intro X e q
    obtain ⟨p,rfl⟩ := v.full q
    intro hp
    rw [v.full.inducedEmb_cut, EReal.coe_mul, EReal.coe_toReal (Form.d_ne_top _ _) hp]
    change H.lineDegree H.line e p ≠ ⊥ at hp
    change N.lineDegree b e (f p) = ↑a * H.lineDegree H.line e p
    rw [v.lineDegree_eq] at hp ⊢
    exact hd e p hp
  obtain ⟨m,hm,hb,ha⟩ := LineLiftAPI.lift _ _ _ _ _ v.generates ha
    (v.full.inducedEmb N f).compat
  exact ⟨m, fun _ p => (hm _).trans (v.full.inducedEmb_cut N f p), hb, ha⟩

theorem lift {l' : κ → N.R.UnitForm} {J : N.LineResolution κ}
    (v : H.LineValid l) (w : J.LineValid l')
    (f : S.Emb T) (r : ι → κ) {a : ℝ}
    (hd : ∀ ⦃X⦄ (e : LineExpr ι X) (p : S.pred X), M.lineDegree l e p ≠ ⊥ →
      N.lineDegree (l' ∘ r) e (f p) = ↑a * M.lineDegree l e p) :
    ∃ m : BasedTMap H.F J.F, H.Lifts J.toArithModel f m ∧
      (∀ i, m.unitForm (H.line i) = J.line (r i)) ∧ m.Affine a 0 :=
  v.lift_target _ f (J.line ∘ r) fun _ e p hp =>
    (w.lineDegree_any (b := l' ∘ r) (fun i => w.realize_line (r i)) e _).trans (hd e p hp)

theorem iso (v : H.LineValid l) {f : S.Emb T} {m n : BasedTMap H.F N.F}
    (hm : H.Lifts N f m) (hn : H.Lifts N f n)
    (he : ∀ i, m.unitForm (H.line i) = n.unitForm (H.line i)) : Nonempty (m.Iso n) := by
  refine LineLiftAPI.iso _ _ _ v.generates ?_ he
  intro X q
  obtain ⟨p,rfl⟩ := v.full q
  exact (hm p).trans (hn p).symm

end LineResolution.LineValid
end OAI.NumberTheory.Langlands.WireSys.ArithModel
