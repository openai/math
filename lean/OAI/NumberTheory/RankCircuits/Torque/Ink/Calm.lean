/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ink.Potential
public import OAI.NumberTheory.RankCircuits.Assembly.NearFlag
public import OAI.NumberTheory.RankCircuits.Assembly.ExchangeCost
public import OAI.NumberTheory.RankCircuits.WFlags.Wear

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


namespace Square.Curve.Bundle

open Assembly.Exchange

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {X Y : C.Obj} {X' Y' : HPrime → H.Obj}
  {x : w.Bundle X X'} {y : w.Bundle Y Y'}
  {b : G.R} {U : X.Flag} {V : Y.Flag}

/-- Calm: nearly optimal on every literal bounded nudge, at sensitivity b.
Sensitivities are in raw units. -/
structure Calm (x : w.Bundle X X') (b : G.R) (U : X.Flag) : Prop where
  pos : 0 < b
  unit : 1 ≼ₐ[G.res t.r.v] b ∧ b ≼ₐ[G.res t.r.v] 1
  vol : x.vol ≺ b
  fits : U.Fits t.r
  mod : t.r.Mod (x.dg U)
  guard {L : X.Flag} : L.Close U → max (x.dg L - x.dg U) 0 ≺ b

structure Cheap (x : w.Bundle X X') (b : G.R) (U : X.Flag) : Prop where
  boxed : ∃ c, c ≼ 1 ∧ U.box c
  low : max (-(x.dg U)) 0 ≺ b

namespace Calm

attribute [local trop_trigger Calm] pos unit vol mod
attribute [local trop_trigger Cheap] Cheap.low

theorem replace (h : x.Calm b U) {L : X.Flag} (close : L.Close U)
    (low : max (x.dg U - x.dg L) 0 ≺ b) : x.Calm b L where
  pos := h.pos
  unit := h.unit
  vol := h.vol
  fits := close.fits h.fits
  mod := by rtrop [h.guard close]
  guard {M} mc := by trop [h.guard (mc.trans close)]

variable [C.Compact] [w.Graded]

theorem move (h : x.Calm b U) (u : X ≃ₕ Y)
    (v : y.vol ≺ b) (p : x.pole y u.hom ≺ b) : y.Calm b (u.move U) where
  pos := h.pos
  unit := h.unit
  vol := v
  fits := h.fits.map u.cutMap
  mod := by rtrop [x.dg_move_mod y u h.fits t.fast (by rtrop)]
  guard {L} close := by
    have pi := x.pole_inverse y u.hom u.symm.hom (by ext; simp) (by ext; simp)
    obtain ⟨k,kp,kf,n⟩ := close
    have c := n.move u.symm
    rw [u.symm_move_move] at c
    have d := x.dg_relative y (h.fits.up t.gaps.2.1.le) c u kp (by trop)
    rw [u.move_symm_move] at d
    rtrop [h.guard (c.close kf)]


theorem exchange (h : x.Calm b U) (g : y.Calm b V)
    {Z : (X ×ₕ Y).Flag} (bounds : Z.Within 0 1)
    (cheap : (x ×ᵥ y).Cheap b Z)
    {k : ℝˢ} (p : 0 ≤ k) (f : k ≼ 1) :
    x.Calm b (fst U V Z k) ∧ y.Calm b (snd U V Z k) := by
  have n := radius (X := U) (Y := V) (mk := show G.Mod k from by trop) p bounds
  have a := n.1.close f
  have c := n.2.close f
  have m := t.gaps.2.1.le
  have d := x.dg_exchange y (h.fits.up m) (g.fits.up m)
    (bounds.fits (by trop) (by trop)) p (by trop)
  exact ⟨h.replace a (by rtrop [g.guard c]), g.replace c (by rtrop [h.guard a])⟩

end Calm

attribute [local trop_trigger Calm] Calm.pos Calm.unit Calm.vol Calm.mod
attribute [local trop_trigger Cheap] Cheap.low

variable {L : X.Flag}

theorem Cheap.close (cheap : x.Cheap b L) (U : X.Flag) : (U+L).Close U := by
  obtain ⟨c,f,b⟩ := cheap.boxed
  obtain ⟨l,r⟩ := (Flag.within_iff _ _ _).mp b
  rw [←Flag.zero_shift] at l r
  simpa using ((Flag.Nudged.refl U).add (Flag.Nudged.of_bracket l r)).close (by trop)

theorem Cheap.fits (cheap : x.Cheap b L) (g) : L.Fits g :=
  let ⟨_,_,h⟩ := cheap.boxed; h.fits (by trop)


variable [C.Compact]

theorem Cheap.scale (cheap : x.Cheap b L) {k : ℝˢ} (f : k ≼ 1) :
    x.Cheap b (L.scale k) where
  boxed := let ⟨_,_,h⟩ := cheap.boxed; ⟨_, by trop, h.scale k⟩
  low := by rw [dg_scale]; rtrop

variable [w.Graded]

theorem Calm.add (h : x.Calm b U) (cheap : x.Cheap b L) :
    x.Calm b (U+L) := by
  apply h.replace (cheap.close _)
  rtrop [x.dg_add (h.fits.up t.gaps.2.1.le) (cheap.fits _)]

theorem Calm.cost (h : x.Calm b U) (cheap : x.Cheap b L) : x.dg L ≺ b := by
  rtrop [x.dg_add (h.fits.up t.gaps.2.1.le) (cheap.fits _), h.guard (cheap.close U)]


theorem Calm.waived (h : x.Calm b U) (cheap : x.Cheap b L)
    {φ} (w : x.Waives φ) :
    max ((U+L).lift φ - U.lift φ - L.lift φ) 0 ≺ b := by
  have d := w.add h.fits (cheap.fits _) h.mod (by rtrop [h.cost cheap]) (h.add cheap).mod
  rtrop [h.guard (cheap.close U)]


/-- A cheap flag in an everywhere nonpositive section bill gives a
calm pushed flag. -/
theorem Arrow.calm {f f'} (ar : x.Arrow y f f')
    (vol : x.vol = 0) (upper : ∀ a, x.d a ≤ 0)
    (p : 0 < b) (unit : 1 ≼ₐ[G.res t.r.v] b ∧ b ≼ₐ[G.res t.r.v] 1)
    (v : y.vol ≺ b)
    (low : max (-(x.dg U)) 0 ≺ b)
    (fits : U.Fits t.r) (fy : V.Fits t.r)
    (push : ∀ r, V.cut r = f.image (U.cut r)) : y.Calm b V := by
  have lx : Legal X' := x.legal_hot
  have ly : Legal Y' := y.legal_hot
  have g := t.gaps
  have main (L : Y.Flag) (fit : L.Fits t.r) (le : L ≤ V) :
      max (y.dg L - y.dg V) 0 ≺ b := by
    have i : x.dg U + y.dg L ≤ₐ[G.res t.r.v] y.dg V := by
      layer r
      by_cases m : t.r.Mod r
      · right
        refine ⟨?_, by rtrop⟩
        have z : x.d ((0 : X.Flag).cut r) = 0 := by
          rw [Flag.cut_zero]; split <;> simp [vol]
        have e := ar.grade (U.cut r) (L.cut r)
        rw [Hom.pass, ←push, sup_of_le_left (le r)] at e
        rtrop [upper (f.stop (U.cut r) (L.cut r))]
      · left
        rw [fits.far m, fit.far m, fy.far m]; simp
    trop

  refine ⟨p,unit,v,fy,?_,?_⟩
  · obtain ⟨r,n,m,w⟩ := fy.bound
    have l := main (Y.const (-r)) (Flag.fits_const m.neg) ((Flag.within_iff _ _ _).mp w).1
    rw [dg_const] at l
    have a := y.dg_window_upper (by trop) m.neg m w (by trop) (k := t.fast)
      (c := y.cap) (fun r _ _ => by rtrop [y.d_le_cap (V.cut r)])
    rtrop [y.mod_cap]
  · intro L cl
    have fit := cl.fits fy
    obtain ⟨k,_,m,n⟩ := cl
    have a := main (L.shift (-k)) (fit.shift (by trop)) n.shift_le
    rw [dg_shift] at a
    rtrop
