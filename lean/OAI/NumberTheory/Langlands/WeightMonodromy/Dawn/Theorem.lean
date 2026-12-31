module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Source
public import OAI.NumberTheory.Langlands.AR.LooseLadderAPI
public import OAI.NumberTheory.Langlands.AR.Dimmer
public import OAI.NumberTheory.Langlands.TraceRoom
public import OAI.NumberTheory.Langlands.LimitLid

/-!
# Compression theorem and its local trail

Single width. Includes passive towers. A trail records local comparison
values by tracing points in limit rooms after restricting along strict
monomorphisms chosen by the search. Negative tails of these restrictions
vanish on nonnegative bounded score input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn

variable {V : Type} {n : V → ℝ} {Ω : Type} {l : Panel.Law Ω}

/-- A strict subrow at base via loose arithmetic. -/
structure Interior (D : Deck n Ω) (h : D.ladder.Good l) where
  Y : ((h.loose .base).R 0).C
  incl : Mor Y (h.whole .base 0 D.X)
  monic : (((h.loose .base).R 0).gen.map incl).Monic
  strict : ((h.loose .base).R 0).Strict incl
  hall (v : V) : ((h.loose .base).R 0).Room ((h.loose .base).clock 0) v Y

def Interior.dim {D : Deck n Ω} {h : D.ladder.Good l} (i : Interior D h) (v : V) :
    BT.Dimmer (0 : D.hall v) (0 : i.hall v) :=
  i.strict.dimmer i.monic (i.hall v) (D.hall v)

variable {R : AR n} {s : R.Stationary} {B : R.Rooms s} {x : R.C}
  (f : PosReal → Stage B x Ω) (l : Panel.Law Ω)

/-- A passive ladder carrying a row obtained by search cuts in lift stages. -/
structure Path (D : Deck n Ω) where
  valid : ∀ Λ, (f Λ).Valid Λ.val l
  I : Type
  U : UFrame I
  ci : U.CI
  k : I → ℝ
  pos (i : I) : 0 < k i
  Λ : I → PosReal
  sub (i : I) : Interior (f (Λ i)).toDeck (valid (Λ i)).tower
  trace : AR.TraceLadder U k (fun i => (valid (Λ i)).tower.loose .base) (fun i => (sub i).Y)
    D.ladder D.X

namespace Path

variable {f l} {D : Deck n Ω} (p : Path f l D)

abbrev limit (v : V) :=
  p.trace.base_clock.btLimit (fun i => (p.sub i).hall v) (D.hall v)

/-- Lift and restrict an observation. -/
def follow (v : V) (y : B v x) (i : p.I) : (p.sub i).hall v :=
  ((p.sub i).dim v).restrict ((f (p.Λ i)).T v y)

end Path

/-- Trail of local comparisons. -/
structure Trail (A : Cartridge B x Ω) extends Path f l A.toDeck where
  dry (v : V) {g} : Score.Bounded g → 0 ≤ g →
    BT.Dry U (fun _ => 0) k (toPath.follow v ((B v x).prism.send g))
  cap (v : V) (t : ℝ) (y : B v x) :
    (A.resonance v).R t y = (toPath.limit v).cap t (toPath.follow v y)

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
open Restr Restr.Packet

/-- At one fixed width, compress a priced entropy tile via its lift stages. -/
class DawnAPI : Prop where
  fire {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {l : Panel.Law Ω}
      {c D : ℝ} (law : s.Law) (price : s.Price c) (hc : 1 ≤ c) (hD : 0 < D)
      {f : PosReal → Stage s.rooms (s.tile D) Ω} (hf : ∀ Λ, (f Λ).Valid Λ.val l) :
    ∃ A : Source s Ω D, A.Good l ∧ Nonempty (Trail f l A.toCartridge)

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
