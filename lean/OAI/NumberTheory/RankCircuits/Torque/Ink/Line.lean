/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ink.Lantern

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


namespace HX.Obj.Flag

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X Y : V.Flag}
open Square

lemma Fits.fine_leak (x : X.Fits g) (y : Y.Fits g) (hg : g ≤ G)
    (f : V ⟶ₕ V) (h : ∀ t, f.image (X.cut t) ⊆ₐ[g] Y.cut t) :
    g.Tiny (X.leak f Y) := by
  suffices X.leak f Y ≤ₐ[G.res g.v] 0 by rtrop [X.leak_nonneg f Y]
  layer t
  by_cases m : g.Mod t
  · right
    have l := (h t).tiny
    rtrop
  · left
    rw [x.far m,y.far m,cut_zero]
    split <;> simp

end HX.Obj.Flag


open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees

variable {z : Archive} {s : Slot}

variable [PlaceAPI]


namespace Ink

variable (F : Cab z) (r : Ready s) {p : HParam} (hp : NS p)
include r hp

private lemma lamp_cut {b f} (h : Test z s b f) (t) :
    f.image ((F.lamp s p).cut t) ⊆ₐ[pin] (F.lamp s p).cut t := by
  obtain ⟨p,i,m,_,rfl⟩ := h.rep r
  have a := ((F.dawn_ret hp).stable (s := s) (by trop) t).scalar
  refine a _ ?_
  change pin.Mod (z.main.price (z.main.powMat p i))
  trop

private lemma close_low : gS.Tiny (((F.ret p).K s.mu).d₁ (F.lamp s p)) := by
  let X : (z.main.X s).Flag := (F.ret p).K s.mu
  let Y := F.lamp s p
  have d := F.dawn_ret hp
  have a : X.Fits gS := (d.boxK _).fits (by trop)
  have b : Y.Fits gS := (d.boxY _).fits (by trop)
  have e (t) : X.cut t ≡ₐ[gS] Y.cut t := by
    have lo := d.ev (s := s) (x := s.mu) (by trop) (by trop) t
    have id : (z.main.ev s s.mu).image (X.cut t) = X.cut t := by
      rw [z.main.ev_self (by trop)]
      ext; simp [Hom.mem_image]
    rw [id] at lo
    apply LeAt.eq_of_approx_dim (lo.weaken_eye (by trop))
    have l := d.lengthK (s := s) (x := s.mu) (by trop) (by trop) t
    change (X.cut t).dim / _ =ₐ[_] (Y.cut t).dim / _ at l
    change ((Y.cut t).dim : ℝˢ) ≤ₐ[_] ((X.cut t).dim : ℝˢ)
    have m : z.main.G.res s.mu ≼ₐ[z.main.G.res gS.v] 1 := by rtrop
    have n : z.main.G.res s.mu ≠ 0 := by rtrop
    have q := l.mul_right m
    rw [div_mul_cancel₀ _ n,div_mul_cancel₀ _ n] at q
    rtrop only [q]
  suffices X.d₁ Y =ₐ[z.main.G.res gS.v] 0 by
    change gS.Tiny (X.d₁ Y)
    rtrop
  layer t
  by_cases m : gS.Mod t
  · right
    rtrop only [m,(e t).1.tiny,(e t).2.tiny]
  · left; rw [a.far m,b.far m]; simp

theorem lamp_floats : Floats z s (F.lamp s p) := by
  have d := F.dawn_ret hp
  have hs : z.main.Live s := by trop only [r]
  have a := z.main.ev_surj (x := 2*s.mu) hs (by trop only [r]) (by trop only [r])
  let lo : (z.main.X s).Flag := (F.ret p).K s.mu
  let hi := a.push ((F.ret p).K (2*s.mu))
  have box : hi.box amplitude := (d.boxK _).map a.cutMap
  have fits : (F.lamp s p).Fits pin := (d.boxY _).fits (by trop only [r])
  refine Back.floats (x := lo) (x' := hi)
    ⟨⟨fits,fun f h => fits.fine_leak fits (by trop only [r]) _ (lamp_cut F r hp h)⟩,
      ?_,?_,close_low F r hp,calm_eval F r hp hi box (fun _ => rfl)⟩
  · intro f h
    have lf : lo.Fits pin := (d.boxK _).fits (by trop only [r])
    refine lf.fine_leak (box.fits (by trop only [r])) (by trop only [r]) _ ?_
    obtain ⟨q,i,m,c,rfl⟩ := h.rep r
    have pass : z.main.Pass s.mu (2*s.mu) (z.main.powMat q i) :=
      ⟨by trop only [r],by trop only [r],z.main.ok_powMat q i,by trop only [c rfl]⟩
    have e := z.main.ev_vx hs pass
    rw [z.main.ev_self hs,Hom.comp_id] at e

    intro t
    rw [←e,Hom.image_comp,Hom.image_leAt]
    refine (d.vx (x := s.mu) (y := 2*s.mu) (by trop only [r]) (by trop only [r]) _ pass t).trans ?_
    exact Hom.image_leAt.mp (LeAt.refl _)
  · intro f h
    refine (box.fits (by trop only [r])).fine_leak fits (by trop only [r]) _ ?_
    intro t
    have e : hi.cut t ⊆ₐ[pin] (F.lamp s p).cut t :=
      d.ev (s := s) (x := 2*s.mu) (by trop only [r]) (by trop only [r]) t
    exact Hom.image_leAt.mpr (e.trans (Hom.image_leAt.mp (lamp_cut F r hp h t)))
