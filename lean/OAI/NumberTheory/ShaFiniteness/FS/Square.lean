module

public import OAI.NumberTheory.ShaFiniteness.FS.Plate

/-!
# Basic square

We first bundle the data also applicable on a (possibly
vanishing-mass) optimizer bin in reconstruction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)

structure Cabinet (D : Script) where
  W : WC D.wt
  [sound : W.Sound]
  menu : Menu
  slot (s : menu) : Plate D W s.val
  full (s) : (slot s).Full
  V (w : ℝ) : W.Bundle
  neutral (w) : (V w).Semistable
  ev (s) (w) : (V w).obj ⟶ₒ (slot s).obj
  ev_integral (s w) : (V w).Fee ((slot s).can w) (ev s w) 0
  surj (s) : ∃ w, Function.Surjective (ev s w)
  inj (s) {w} : w ≤ s.val.width → Function.Injective (ev s w)
  send (T : D.R) (w w') : (V w).obj ⟶ₒ (V w').obj
  send_integral {T : D.R} : T.Good D.n → ∀ {w w'}, w + T.cost D.n ≤ w' →
    (V w).Fee (V w') (send T w w') 0
  ev_send (s) {T : D.R} : T.Good D.n → ∀ {w w'}, w + T.cost D.n ≤ w' →
    (ev s w').comp (send T w w') = ((slot s).vert T).comp (ev s w)
  radix (q) {d w w'} : 0 ≤ d → 0 ≤ w → w' = d + w →
    (send 1 d w').range ⊓ (send (D.pow q d) w w').range = ⊥
  res (s t) : (slot s).obj ⟶ₒ (slot t).obj
  rhot (s t) (u) : ((slot s).loc u).Hom ((slot t).loc u)
  res_ev {s t : menu} : t.val.Thin s.val → ∀ w, (res s t).comp (ev s w) = ev t w
  res_act {s t : menu} : t.val.Thin s.val → ∀ {T : D.Bop}, T.Rat →
    (res s t).comp ((slot s).act T) = ((slot t).act T).comp (res s t)
  rsync {s t : menu} : t.val.Thin s.val → ∀ w w' u,
    ((slot s).can w).Sync ((slot t).can w') (res s t) u (rhot s t u)
  rhot_base {s t : menu} : t.val.Thin s.val → ∀ u,
    (rhot s t u).Sends ((slot s).base u) ((slot t).base u)
  rhot_enf {s t : menu} : t.val.Thin s.val → ∀ u,
    (rhot s t u).Sends ((slot s).enf u) ((slot t).enf u)

attribute [instance] Cabinet.sound

/-- Basic square. -/
structure Square (D : Script) extends Cabinet D where
  V_vol (w) : (V w).obj.vol = max w 0
  slot_vol (s : menu) : (slot s).obj.vol = s.val.width

namespace Cabinet
variable {D : Script} (C : Cabinet D)

/-- Reserved long slots. -/
def long (n : ℕ) : C.menu := ⟨Stamp.long n, C.menu.reserved n⟩

@[simp] theorem long_width (n : ℕ) : (C.long n).val.width = n+1 :=
  Stamp.long_width n

end Cabinet
end OAI.NumberTheory.ShaFiniteness
