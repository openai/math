module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.FoldBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Clean

/-! # Score compatibility on clean movements -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame
open Shadow
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} [W.Laws] {P : Pool W.Live} {d : Model k P} {M : Type}
variable {F : W.Frame d} {s : Scores A d.R}

theorem Sound.clean_move (H : F.Sound) (p : P.Move) : F.Clean p (d.move p) := by
  intro w v h
  have hs : (w.move p).rows ⊆ v.rows := by
    rw [Pool.Word.rows_move]
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact h j hj
  obtain ⟨Y,e,hY,he,heq⟩ := H.extend _ _ hs
  exact ⟨Y,e,hY,he, fun x => (H.move w p x).trans (heq x)⟩

theorem Sound.clean_rowFold (H : F.Sound) {B : Stage (fun _ : M => d)} (p : B.Rows) :
    F.CleanFold (B.rowFold p) :=
  ⟨fun _ _ => rfl, fun _ => H.clean_move (B.rowMove p)⟩

theorem Clean.pres {σ g} (h : F.Clean σ g) (H : F.Good s) : s.Pres s 1 g := by
  classical
  apply H.pres_global
  intro w
  obtain ⟨v,hv⟩ := P.exists_word (w.rows.image σ)
  obtain ⟨Y,e,hY,he,heq⟩ := h w v (fun _ hi => hv.symm ▸ Finset.mem_image_of_mem _ hi)
  apply (((W.whisker Y hY).trans (W.transport he he)).trans (H.pres v)).adjust
    _ (fun x => (heq x).symm)
  rw [mul_one, ← W.size_iso e, W.size_tensor, mul_inv_rev,
    ← mul_assoc, mul_inv_cancel₀ hY.ne', one_mul]

