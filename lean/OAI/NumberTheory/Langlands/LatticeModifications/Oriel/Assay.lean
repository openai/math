module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reckon

/-! # Horizontal assay

Coin value (length on a billed claim) is the calibrated receipt mass
times a price depending continuously on width. This is the **length**
rate, not Brilliance (colength) rate. Claims transport along tapes at
increasing or equal width.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG Lab Filter Supply PIT Emission XP
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false


section
variable {I : Type} {M : Machine I}

/-- Valid stamping at a given limiting mass. -/
def AtOre (s : Station I) (p : Batch M.N) (c : ℝ) : Prop :=
  ∃ g : Stamping p, Stamping.Valid s g ∧ Tendsto (Stamping.mass s g) s.U.f (𝓝 c)

end

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

/-- Motion on two vaults. -/
abbrev rail {p q : Batch (x.machine m).N}
    (h : Ok U m p) (k : Ok U m q) (f : Tape (x.machine m) p q) :=
  (step x U).map (vault U m h) (vault U m k) (f.map (x.lamp m))

variable (t U F a m)

/-- Assay for any yaw. -/
structure Assay (y : ℚ) where
  price : Qty → ℝ
  continuous : Continuous price
  ok {p : Batch (x.machine m).N} {w} : Swarm (m.station U F) w p → Ok U m p
  forms {p w} : Swarm (m.station U F) w p →
    Receipts.Valid U (Office.forms (x.machine m) p)
  grade {p w r c} (live : Live F a w y) (h : Swarm (m.station U F) w p)
    (g : AtOre (m.station U F) p c) (v : Receipts.Valid U r) :
    (len _).sb (cut t U F a m y (ok h) r) = c * price w
  sends {p q w w' r r'} (live : Live F a w y) (h : Swarm (m.station U F) w p)
    (h' : Swarm (m.station U F) w' q) (le : w ≤ w')
    (v : Receipts.Valid U r) (v' : Receipts.Valid U r') (f) :
    (rail (ok h) (ok h') f).push (cut t U F a m y (ok h) r) ≤
      cut t U F a m y (ok h') r'

variable {t U F a m}

class OreLaw : Prop where
  grant [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {t : Narrow x} {U F a m b s}
    (hb : t.Backed U F a m b s)
    (y : ℚ) : Nonempty (Assay t U F a m y)

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
