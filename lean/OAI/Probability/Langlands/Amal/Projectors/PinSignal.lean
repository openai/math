module

public import OAI.Probability.Langlands.Amal.Projectors.Mirrors
public import OAI.Probability.Langlands.Amal.Projectors.Town.District
import OAI.NumberTheory.Langlands.Ctx.Emb.PositionPair

/-!
# Signal on the pinned row

The label read from an extra row matches one on the pinned row;
the latter is independent of that row.
-/

noncomputable section

namespace OAI.Probability.Langlands.Amal.Projectors

open NumberTheory.Langlands

open Meter Port Bridge Ctx
open scoped Ac

section

variable {B : Ac.{0}} [Tensor B] {X Y Z : B}

/-- Independence at operator level. -/
private def Silent (t : Mor (X ⊗ₒ Y) (X ⊗ₒ Y)) : Prop :=
  (t13 X X Y).insert t = X ◁ₐ t

private theorem silent_coeff (t : Mor Y Y) : Silent (X ◁ₐ t) := by
  unfold Silent
  change (alongside X (inr X Y)).insert _ = _
  rw [alongside_insert, insert_inr]

private theorem silent_insert {t : Mor (X ⊗ₒ Y) (X ⊗ₒ Y)} (h : Silent t)
    (p : Port Y Z) : Silent ((alongside X p).insert t) := by
  change (alongside X (inr X Z)).insert _ = _
  rw [← insert_trans, alongside_trans, ← inr_trans_tensor (Port.refl X) p,
    ← alongside_trans, insert_trans]
  change (alongside X (alongside X p)).insert ((t13 X X Y).insert t) = _
  rw [show (t13 X X Y).insert t = _ from h, alongside_insert]

private theorem silent_agree [Abel B] [Measured B] [TensorMeasured B]
    {I J : Type} {m : Stamp (X ⊗ₒ Y) (Bulbs I J)} (h : ∀ t, Silent (glow m t)) :
    Agree m m := by
  rw [Agree, ← tap_13]
  refine ext_glow fun t => ?_
  rw [glow,glow,prism_tap,prism_lcyl]
  exact h t

end

variable {A B : Ac.{0}}
  [Tensor A] [Abel A] [Measured A]
  [Tensor B] [Abel B] [Measured B]
  {j : TFun A B} {prob : List (ℕ × ℕ) → ℝ}
  (b : Bridge j prob)

private theorem pin_silent : Silent b.q := by
  let x := leaf false
  let y := leaf true
  have h := b.independent (.pair (.refl x) (.inr x y)) (.inr x edge) (by rfl)
  rw [← insert_edge, ← insert_edge, Emb.port_pair, Emb.port_refl, Emb.port_inr,
    Emb.port_inr, insert_inr] at h
  exact h

variable [TensorMeasured A] [TensorMeasured B] {b}

public theorem Town.pin_beam [LengthComplete B] (T : Town b)
    (m : Stamp (b.row ⊗ₒ T.W) GridSpectrum.Extra)
    (h : ∀ t, glow m t = T.beam t) :
    ∃ n, Mirror b m n ∧ Agree n n := by
  have ex (t) : ∃ z, MatchOp b (glow m t) z ∧ Silent z := by
    rw [h]
    obtain ⟨_|_,_⟩ := t
    · exact ⟨_,match_cell b _, silent_insert (pin_silent b) _⟩
    · exact ⟨_,match_ext b _,silent_coeff _⟩
  choose z hz hs using ex
  obtain ⟨n,hn,hz⟩ := mirror_lift b m z hz
  exact ⟨n,hn,silent_agree fun t => by rw [hz]; exact hs t⟩

end OAI.Probability.Langlands.Amal.Projectors
