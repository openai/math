/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Toll.Gilt
public import OAI.NumberTheory.RankCircuits.Torque.Toll.Gate
public import OAI.NumberTheory.RankCircuits.Torque.Probe.PivotOk

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
set_option synthInstance.maxSize 4096
open Pas Igneous Igneous.Freeze
namespace Prism.Rotor


variable {z : Archive} {m : ℕˢ} {D : Rotor z.Spect m}
variable {s : Slot} {p : HPrime} {u : Mode}
variable (hs : z.main.Live s) (hp : z.main.Has p)
include hs hp

namespace Valid

variable {t : ℝˢ} (h : D.Valid t)
include h

lemma dyHome_sorted (hu : z.main.PilotMode u) (r) :
    z.main.dyHome s p u (D.sorted z s r) =
      (z.hawser.hot s p u).stripe (D.paint r) +
        (z.main.rampY s p u).scale D.a h.ma := by
  rw [h.sorted_eq, z.hawser.dyHome_stripe hs hp hu (z.hawser.rampX_split hs _ _) (h.ink r),
    Flag.plus_comm, Station.rampY, Station.dyHome, dy_scale _ hp]

lemma dyHome_plain_cut (w : D.Sized) (hu : z.main.Valid u) (x) :
    (z.main.dyHome s p u (D.plain z s)).cut x =
      ((z.hawser.hot s p u).seat D.encode).image
        ((z.main.dyHome s p u (D.sorted z s (natural _))).cut x) := by
  have sp := z.hawser.home_spec_seat hs hp hu (h.fitsSeat w)
  rw [← h.pulse w hs] at sp
  let v : (z.main.Y s p u).Aut := ⟨_, h.hotEncode hs hp hu w⟩
  change (z.main.home s u).Spec (z.main.home s u) p _ v.hom at sp
  unfold plain Station.dyHome
  rw [Spec.dy_move (a := z.main.home s u) (b := z.main.home s u) (p := p) (v := v) sp, Iso.cut_move]

end Valid

lemma dyHome_gate (T : Torch z) (hu : z.main.Valid u) (v : (z.main.Y s p u).Aut)
    (hv : v.hom = z.main.brY s p u u (T.branch (T.pivot (-D.k))))
    (hf : z.main.FliesB s p u u (T.branch (T.pivot (-D.k)))) :
    z.main.dyHome s p u (D.gate T s) = v.move (z.main.dyHome s p u (D.plain z s)) := by
  have sp := z.main.home_spec_br hs hp hu hu
    (by trop [z.main.priceB_le (T.pivot_ok (-D.k)), T.pivot_ht (-D.k)]) hf
  rw [← hv, ← T.yaw_hom hs] at sp
  exact sp.dy_move _

end Prism.Rotor
end OAI.NumberTheory.RankCircuits
