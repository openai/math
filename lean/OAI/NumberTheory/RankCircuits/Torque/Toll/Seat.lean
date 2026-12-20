/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Toll.Basis
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Hawser
public import OAI.NumberTheory.RankCircuits.Torque.Prism.Stripe

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
set_option synthInstance.maxSize 4096

open Pas

variable {z : Station}
variable {S : NSA.Obj.{0}} [HIdx S] (w : Hawser z S)
variable {s : Slot}

namespace Pas.Hawser

lemma raw_seat (hs : s.Mod z.u) {M} (hm : z.Worn M) {P : zMat S}
    {c : ℝˢ} (m : z.u.Mod c) (h : z.ht (w.map P) ≤ₐ[z.u.v] c) :
    (z.slot s 0 M).Budget z.u (z.slot s 0 M) ((w.cold s).seat P) (c*s.nu) := by
  have f := z.slot_ver hs (x := 0) (by trop) m hm hm (w.ok P) (by trop)
    (fun _ _ => w.flies ..)
  have g := z.slot_price_width (s := s) (by trop) m (y := 0) (by trop) hm
  have a := g.comp f
  rw [Hom.id_comp] at a
  exact a.relax (by xtrop)

lemma raw_mask (hs : s.Mod z.u) {M} (hm : z.Worn M) (d : Pas.Swatch S) :
    (z.slot s 0 M).Budget z.u (z.slot s 0 M) ((w.cold s).mask d) 0 := by
  simpa only [zero_mul, Board.mask] using w.raw_seat hs hm (P := zMask d) (c := 0) (by trop)
    (by trop [w.ht (zMask d), zHt_mask d])

end Pas.Hawser

namespace SQ.Fixture

lemma striped_lower (k : Fixture z) (hs : s.Mod z.u)
    {F : (z.X s).Flag} (hf : F.box 1)
    {f} (d : (w.cold s).Striped f F) :
    -(7*k.tax s) ≤ₐ[z.u.v] (k.bank s).dg F := by
  apply k.bank_window hs hf
  intro x
  rw [d x]
  exact k.range_lower hs _ (w.raw_mask hs k.worn_base _)

end SQ.Fixture
end OAI.NumberTheory.RankCircuits
