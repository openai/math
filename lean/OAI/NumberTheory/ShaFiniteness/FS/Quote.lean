module

public import OAI.NumberTheory.ShaFiniteness.FS.Width
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Quote

/-!
# Quotient bounds by width transport
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s t : Stamp}

namespace Plate

variable (P : Plate D W s)

theorem quote_pow {w c e} {X : P.obj.Cut} (h : (P.can w).Quote X c e) (q x) :
    (P.can (w+x)).Quote ((P.vert (D.pow q x)).map X) (c + s.lo q x) e := by
  have k := h.map (P.integral_twist q x w)
  have k' := Bundle.Quote.restore (A := P.can (w+x))
    (L := P.tiltBases (D.fiber q) x) (hl := P.tiltBases_fin (D.fiber q) x) k
    (D.fiber q) (fun u hu => ite_eq_right hu) (fun _ => s.lo q x)
    (fun u hu => by
      rw [Board.tiltBases, ite_eq_left hu, ← (D.mem_fiber _ _).mp hu]
      exact P.shift_lo ..)
  rwa [← Finset.sum_mul, D.sum_fiber_wt, one_mul] at k'

theorem quote_top_width {w c e} (h : (P.can w).Quote ⊤ c e) (q) (w') :
    (P.can w').Quote ⊤ (c + s.lo q (w'-w)) e := by
  have k := P.quote_pow h q (w'-w)
  rw [add_sub_cancel, P.stable_top.pow] at k
  exact k

end Plate
end OAI.NumberTheory.ShaFiniteness
