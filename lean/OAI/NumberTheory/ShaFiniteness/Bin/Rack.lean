module
public import OAI.NumberTheory.ShaFiniteness.Bin.Res
public import OAI.NumberTheory.ShaFiniteness.Bin.View

/-!
# Plate side of the bin cabinet
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FS.Bin
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} [TapeTheory] {S : FS D} {b : S.Bin} {e : Gate →* Gate}

/-- Data to complete the remnant slot plates to a cabinet. -/
structure Rack (h : b.Respects e) where
  V (w : ℝ) : S.W.Bundle
  neutral (w) : (V w).Semistable
  ev (s) (w) : (V w).obj ⟶ₒ b.spanObj s
  integral_ev (s w) : (V w).Integral (b.span s w) (ev s w)
  surj (s) {w} : s.val.width + b.δ ≤ w → Function.Surjective (ev s w)
  inj (s) {w} : w ≤ s.val.width → Function.Injective (ev s w)
  send (T : D.R) (w w') : (V w).obj ⟶ₒ (V w').obj
  integral_send {T : D.R} : T.Good D.n → ∀ {w w'}, w + T.cost D.n ≤ w' →
    (V w).Integral (V w') (send T w w')
  ev_send (s) {T : D.R} : T.Good D.n → ∀ {w w'}, w + T.cost D.n ≤ w' →
    (ev s w').comp (send T w w') = ((h.slot s).vert T).comp (ev s w)
  radix (q) {d w w'} : 0 ≤ d → 0 ≤ w → w' = d + w →
    (send 1 d w').range ⊓ (send (D.pow q d) w w').range = ⊥
  res_ev {s t : S.menu} : t.val.Thin s.val → ∀ w, (b.res s t).comp (ev s w) = ev t w

variable {h : b.Respects e}

@[implicit_reducible]
def Rack.cabinet (r : Rack h) : Cabinet D where
  W := S.W
  menu := S.menu
  slot := h.slot
  full := h.full
  V := r.V
  neutral := r.neutral
  ev := r.ev
  ev_integral := r.integral_ev
  surj s := ⟨_, r.surj s le_rfl⟩
  inj := r.inj
  send := r.send
  send_integral := r.integral_send
  ev_send := r.ev_send
  radix := r.radix
  res := b.res
  rhot := b.rhot
  res_ev := r.res_ev
  res_act k := h.res_act k
  rsync k := b.rsync k
  rhot_base k := h.rhot_base k
  rhot_enf k := h.rhot_enf k

end OAI.NumberTheory.ShaFiniteness.FS.Bin
