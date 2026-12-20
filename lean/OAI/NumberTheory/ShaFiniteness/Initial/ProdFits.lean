module
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal

/-!
# Binary products preserve boundedness for realification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX HX.Obj Curve
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  [C.Compact] [R.Graded]
  {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {a : R.Bundle X X'} {b : R.Bundle Y Y'}

theorem Fits.prod (h : Fits a) (k : Fits b) : Fits (a.prod b) where
  dim := by rw [dim_prod]; trop only [h.dim,k.dim]
  vol := by rtrop only [a.vol_prod b,h.vol,k.vol]
  upper := by
    obtain ⟨c,hc,u⟩ := h.upper
    obtain ⟨d,hd,v⟩ := k.upper
    refine ⟨c+d, by trop, fun U => ?_⟩
    have l := (a.arrow_fst b).push_d U
    have r := (a.arrow_snd b).push_d (U ⊓ (Hom.fst X Y).ker)
    have e : U ⊓ (Hom.fst X Y).ker ⊓ (Hom.snd X Y).ker = ⊥ := by
      refine le_bot_iff.mp ?_
      intro p x hx
      simp [hx_mem, El.ext_iff] at hx ⊢
      exact ⟨hx.1.2,hx.2⟩
    rw [e,Bundle.d_bot] at r
    rtrop only [l,r,u ((Hom.fst _ _).image U),v ((Hom.snd _ _).image (U ⊓ (Hom.fst _ _).ker))]

end OAI.NumberTheory.ShaFiniteness.RC
