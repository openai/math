/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Toll.Reflect
public import OAI.NumberTheory.RankCircuits.Torque.Toll.Portico
public import OAI.NumberTheory.RankCircuits.Torque.Probe.Veil
public import OAI.NumberTheory.RankCircuits.Torque.Probe.Chip

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
set_option synthInstance.maxSize 4096
open Pas Igneous Igneous.Freeze
namespace Prism.Rotor


variable {z : Archive} [Keeps z] {m : ℕˢ} {D : Rotor z.Spect m}

lemma Valid.window {s : Slot} (hs : z.main.Live s) (h : D.Valid s.t)
    (w : D.Sized) (T : Torch z) :
    SQ.Fixture.Shows (D.plain z s) (D.gate T s) haze := by
  have hp : z.main.Has z.main.q := z.main.q_mem
  intro x
  rw [dyHome_gate hs hp T z.main.valid_sep _ (pivot_sep T hs hp _) (pivot_sea ..), Iso.cut_move,
    h.dyHome_plain_cut hs hp w z.main.valid_sep, h.dyHome_plain_cut hs hp w z.main.valid_sep,
    h.dyHome_sorted hs hp (by trop)]
  exact h.veil hs hp T (shelters_ell T) w h.ma x

end Prism.Rotor
end OAI.NumberTheory.RankCircuits
