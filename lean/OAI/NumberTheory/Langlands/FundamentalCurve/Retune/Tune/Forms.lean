module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.ORaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Null
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Locally

import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule

/-! Comparison of forms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

namespace Tune
variable [Points k] [Points l] {e : Retag k l} {neg : Bool}
  (t : Tune e neg) {R S : CommAlgCat.{0} k}
  [HaveOmega k] [HaveOmega l]
  (d : Deco (e.al R)) {d' : Deco (e.al S)} {f : R ⟶ S}
open Deco

def matchO : Match (oRaw k) (oRaw l) e.read (e.visit _) where
  change X := (t.expr X.data).restrictScalars ℝ
  natural g x := t.expr_map (arrow_hom (e.read.map g)) x
  null := t.expr_null ..

def forms : (e.deco d).O ≃ₗ[ℝ] d.O :=
  t.matchO.equiv (booth d)

lemma forms_realize (x) :
    t.forms d (Expr.realize x) = Expr.realize (t.expr d x) :=
  t.matchO.equiv_π (booth d) x

variable {d} in
lemma forms_natural (h : (e.deco d).Hom (e.deco d') f) (x) :
    t.forms d' (h.omap x) = (e.deco_hom.mp h).omap (t.forms d x) :=
  (t.matchO.res_equiv (step h) x).symm

lemma verify (x : (e.deco d).O) {y z : d.O}
    (h : ∀ ⦃S d' f⦄ (u : (e.deco d).Hom (e.deco d') (f : R ⟶ S)) (w),
      Expr.realize w = u.omap x → (e.deco_hom.mp u).omap y = (e.deco_hom.mp u).omap z) :
    y = z := by
  refine Locally.eqm (X := d.test) (isSheaf_omega l) (move ?_ (omega_locally x))
  rintro _ _ _ u ⟨w,p⟩
  exact h u w p

lemma forms_i (x) :
    t.forms d (Complex.I • x) = sign neg (Complex.I • t.forms d x) := by
  refine verify d x fun _ _ _ u w p => ?_
  rw [← t.forms_natural u, sign_thru, map_smul, map_smul (e.deco_hom.mp u).omap,
    ← t.forms_natural u, ← p, ← Expr.realize_i, forms_realize, forms_realize,
    expr_i, sign_thru, Expr.realize_i]

omit [HaveOmega k] in
private lemma reals {a : Deco R} {b : Deco S} (h : a.Hom b f) (r : Reals R) (x) :
    h.omap (a.act (toComplex r) x) =
      b.act (toComplex (r.comp (spaceMap f.op))) (h.omap x) :=
  h.omap_act ..

lemma forms_reals (a : Reals R) (x) :
    t.forms d ((e.deco d).act (toComplex a) x) = d.act (toComplex a) (t.forms d x) := by
  refine verify d x fun _ _ _ u w p => ?_
  rw [← t.forms_natural u, reals, reals, ← t.forms_natural u, ← p, ← Expr.realize_smul,
    forms_realize, forms_realize, map_smul, Expr.realize_smul]
  rfl

end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
