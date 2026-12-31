module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk
public import OAI.NumberTheory.Langlands.RankPP.Edge

/-!
# Restriction to a horizontal cut
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Desk
open ArithmeticIntersections.Packet

variable {t : Terrain}

/-- `E` identified with an interval in `D`.
Wheels need not fill theirs; instead we can take the regenerated subpalettes.
Switches survive when the strong split respects the horizontal cut.
Scale factors automatically agree. -/
structure Inset (E D : Desk t) where
  h : E.H.Edge D.H
  s : E.S.Edge D.S
  f : E.F.Edge D.F
  w (p) : (E.wheel p).Edge (D.wheel p)
  h_full : h.Full
  s_full : s.Full
  f_full : f.Full
  s_hs {a} (x : E.H.pred a) : s (E.hs x) = D.hs (h x)
  f_sf {a} (x : E.S.pred a) : f (E.sf x) = D.sf (s x)
  w_read (p i) {a} (x : E.S.pred a) : w p (E.read p i x) = D.read p i (s x)
  switch {p i u v x} (h : D.Switch p i u v x)
      (hsplit : s ⊤ ⊓ u ⊔ s ⊤ ⊓ v = s ⊤) :
    E.Switch p i (s.down u) (s.down v) (f.down x)

namespace Inset

variable {E D : Desk t} (r : E.Inset D)

/-- The horizontal cut defining the restriction. -/
def top : D.H.Single := r.h ⊤

theorem f_hf {a} (x : E.H.pred a) : r.f (E.hf x) = D.hf (r.h x) := by
  simp only [Desk.hf, RankPP.Emb.comp_app, r.f_sf, r.s_hs]

theorem s_top : r.s ⊤ = D.hs r.top := by
  rw [top, ← r.s_hs, E.hs.app_top]

theorem f_top : r.f ⊤ = D.hf r.top := by
  rw [top, ← r.f_hf, E.hf.app_top]

theorem w_top (p i) : r.w p ⊤ = D.read p i (D.hs r.top) := by
  rw [← r.s_top, ← r.w_read, (E.read p i).app_top]

theorem h_factor : r.h.factor = rk r.top := by
  rw [top, r.h.rk_app, E.H.rk_top_one, mul_one]

theorem s_factor : r.s.factor = rk r.top := by
  rw [← D.hs.rk_app r.top, ← r.s_top, r.s.rk_app, E.S.rk_top_one, mul_one]

theorem f_factor : r.f.factor = rk r.top := by
  rw [← D.hf.rk_app r.top, ← r.f_top, r.f.rk_app, E.F.rk_top_one, mul_one]

theorem w_factor (p) : (r.w p).factor = rk r.top := by
  rw [← D.hs.rk_app r.top, ← (D.read p 0).rk_app, ← r.w_top, (r.w p).rk_app,
    (E.wheel p).rk_top_one, mul_one]

theorem s_down_hs {a} (x : D.H.pred a) :
    r.s.down (D.hs x) = E.hs (r.h.down x) := by
  apply r.s.injective
  rw [r.s_hs, r.s_full.app_down, r.h_full.app_down, D.hs.app_inf,
    ← r.s_hs, E.hs.app_top]

theorem f_down_sf {a} (x : D.S.pred a) :
    r.f.down (D.sf x) = E.sf (r.s.down x) := by
  apply r.f.injective
  rw [r.f_sf, r.f_full.app_down, r.s_full.app_down, D.sf.app_inf,
    ← r.f_sf, E.sf.app_top]

end Inset

end OAI.NumberTheory.Langlands.GaloisReciprocity.Desk
