/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Clip

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t t' : Roof G} {W : Curve C H t} {W' : Curve C H t'}
  {X : C.Obj} {X' X'' : HPrime → H.Obj}

/-- Passing to a label with controlled mark difference. -/
structure Tilt (a : W.Bundle X X') (b : W'.Bundle X X'') : Prop where
  same_h : t'.h = t.h
  same_r : t'.r = t.r
  mod_gap (U : X.Sub) : t.r.Mod (b.mark U - a.mark U)
  cont {U V : X.Sub} : t.r.Tiny (U.delta V) →
    b.mark U - a.mark U =ₐ[t.r.v] b.mark V - a.mark V

namespace Tilt

variable {a : W.Bundle X X'} {b : W'.Bundle X X''} (h : a.Tilt b)
include h

theorem symm : b.Tilt a where
  same_h := h.same_h.symm
  same_r := h.same_r.symm
  mod_gap U := by rw [h.same_r]; rtrop -triggers only [h.mod_gap U]
  cont := by rw [h.same_r]; intros _ _ e; rtrop -triggers only [h.cont e]

variable [C.Compact]

variable {U : X.Sub}

private theorem lower {V : X.Sub} (hv : a.Best U V t.fast) :
    b.mark V - a.mark V ≤ b.clip U t'.fast - a.clip U t.fast := by
  rw [hv.clip]
  have low := b.le_clip U V t'.fast
  rw [Roof.rate_fast,h.same_h] at low
  rw [Roof.rate_fast]
  cash

theorem mod_d_gap (U : X.Sub) : t.r.Mod (b.d U - a.d U) := by
  have aux (U : X.Sub) : t.r.Mod (b.clip U t'.fast - a.clip U t.fast) := by
    obtain ⟨V,hv⟩ := a.best U t.fast
    obtain ⟨Y,hy⟩ := b.best U t'.fast
    rtrop -triggers only [h.lower hv, h.symm.lower hy, h.mod_gap V, h.mod_gap Y]
  unfold d
  rtrop -triggers only [aux U,aux ⊥]

theorem affordable (U : X.Sub) : t'.r.Mod (b.d U) ↔ t.r.Mod (a.d U) := by
  rw [h.same_r]
  rtrop -triggers only [h.mod_d_gap U]

variable [W.Sound] [W'.Sound]

theorem clip_gap (u : t.r.Mod (a.d U)) :
    b.clip U t'.fast - a.clip U t.fast =ₐ[t.r.v] b.mark U - a.mark U := by
  obtain ⟨V,hv⟩ := a.best U t.fast
  obtain ⟨Y,hy⟩ := b.best U t'.fast
  have ey := hy.close ((h.affordable U).mpr u)
  rw [h.same_r] at ey
  rtrop -triggers only [h.lower hv, h.symm.lower hy, h.cont (hv.close u), h.cont ey]

theorem degree (u : t.r.Mod (a.d U)) :
    b.d U - a.d U =ₐ[t.r.v] b.mark U - a.mark U := by
  have z := h.clip_gap (U := ⊥) (by simp; rtrop)
  rw [mark_bot,mark_bot] at z
  unfold d
  rtrop -triggers only [h.clip_gap u,z]

theorem volume :
    b.vol - a.vol =ₐ[t.r.v] b.mark ⊤ - a.mark ⊤ :=
  h.degree (a.mod_vol)

end Tilt

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
