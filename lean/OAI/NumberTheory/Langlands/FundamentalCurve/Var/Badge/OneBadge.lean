module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Badge
import OAI.NumberTheory.Langlands.TensorPP.InsertPP

/-!
# Solo mark as overlay
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open CategoryTheory.Langlands

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorExact N]
variable {M : ModeAlg} {P : Palette N}
variable {B : Badge P} {S : Scene P} {L : Meter M P}

theorem Badge.one_overlay (hb : B.Sound S L) (m : Machine P)
    (f : Shape.leaf.pos ↪ m.A.pos) :
    B.overlay S m .leaf f (Equiv.refl _) = B.solo m (f ()) := by
  classical
  have h : (Finset.univ : Finset Shape.leaf.pos) = {()} := by decide
  unfold overlay
  dsimp only
  rw [h, Finset.inf_singleton, dite_eq_right (not_not.mpr rfl), inf_top_eq]
  let cells := Ctx.leaf B.coin
  have e : (Ctx.Emb.refl (.leaf m.amb)).pair (Ctx.Emb.leaf cells ()) = .refl _ :=
    Ctx.Emb.ext (by rintro (_|_) <;> rfl)
  erw [e]
  unfold place
  erw [TensorPP.insert_refl]
  exact inf_eq_right.mpr (hb.sub ..)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
