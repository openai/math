module

public import OAI.NumberTheory.ShaFiniteness.Tape.Regular
public import OAI.NumberTheory.ShaFiniteness.Tape.Overlap
public import OAI.NumberTheory.ShaFiniteness.Tape.Read
public import OAI.NumberTheory.ShaFiniteness.Tape.Bridge
public import OAI.NumberTheory.ShaFiniteness.Tape.Price
public import OAI.NumberTheory.ShaFiniteness.Flags.Action

/-!
# Vertical arithmetic: API

In `OAI.NumberTheory.ShaFiniteness.Tape`:

* **Basic**: data definitions (`Tape`, generic cut, saturation, height, admissible cuts,
  digit readout, vertical reductions, lattice histories and degrees, solutions, section
  profiles, HN delays).
* **Theory**: `Tape.Valid` bundles core laws; `TapeTheory` gives `S.tape` on any `Square`.
* **History**: moves and substitution (`instCut`).
* **Delay**: abstract calculus of greatest optimizers in a rank lattice.
* **Module**: modules of sections, neutrality, generation.
* **Cuts**: closure for the cut classes `Small`, `Adm`, `Cheap`, `Sp`; height and gate motion.
* **Section**: `sat`, `sol`, `sec`; scalar and power reflection.
* **Loss**, **LossAPI**: degree bounds and identities using vertical local indices.
* **Profile**: optimizer saturation, profile lengths, motion on degree and `hn`.
* **Regular**: HN stability under history approximation; `exists_approx`.
* **Price**: support theorem for the price flag.
* **Overlap**: intersection of radix blocks in tape; also `len_digit_sec`, `Opt.digit_sec`.
* **Read**: vertical digit readout; asymptotic isometry.
* **Bridge**: clearing scalar for moves; near-exhaustion (`dist_bridge`), exact recovery.

Also:

* **FS.Send**, **FS.SendMotion**: send maps between widths and evaluation.
* **Cross.Readout**: digit readout of state flags.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Tape
open OAI.NumberTheory.HeckeWeil.AR

theorem price_motion {D : Script} {S : Square D} (t : Tape S) [t.Valid] [FlagTheory.{1}]
    (g : Gate) (B : t.Hist) :
    t.price (B.instCut (t.motion g)) = gateAct t.motion g (t.price B) := by
  refine cut_ext fun _ => ?_
  rw [cut_gateAct,cut_price,cut_price,t.hn_motion]

end OAI.NumberTheory.ShaFiniteness.Tape
