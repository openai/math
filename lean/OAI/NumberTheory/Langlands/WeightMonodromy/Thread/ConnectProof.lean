module

public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.ConnectSheet
import OAI.NumberTheory.Langlands.Tensor.SheetProof.BasicProof

/-! # Connector movement -/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor

open SheetProof

public theorem connectAPI_of_sheet [SheetAPI] [ScoreAPI] : ConnectAPI where
  connectLaw {K _ p τ} hp hz := {
    origin := cost_origin hp hz
    sew := cost_sew hp hz
    move := by
      intro I _ r s x y
      induction x using Sheet.inductionOn
      induction y using Sheet.inductionOn
      rename_i α hα a v β hβ b w
      simp only [connect, Sheet.place_mk, Sheet.zipWith_mk, hp.sheet.cost_mk]
      apply prod_le hp.toLaw a.fmt b.fmt
      intro C D hc hd
      have h := cost_move_finite hp hz r s (a.pull C.e) (v ∘ C.e) (b.pull D.e) (w ∘ D.e)
      simp only [connect, Sheet.place_mk, Sheet.zipWith_mk, hp.sheet.cost_mk, hp.sheet.finite] at h
      exact h.trans (add_le_add (amount_le hp.toLaw (a.prod (b.map fun x => pt r 0 + x))
        (fun i => v i.1 ⬝ᵥ w i.2) (hc.prod (hd.map _))) le_rfl)
  }

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
