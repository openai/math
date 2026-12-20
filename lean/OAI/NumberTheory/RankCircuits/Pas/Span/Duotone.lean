/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Span.Acoustics

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096
namespace Assembly.Cab
variable [PlaceAPI]
variable {z : Archive}

namespace Voice
variable {F : Cab z} (V : Voice F)

def Backed (u : SlotDriver z) : Prop := Caravan u V.w
def cold (u : SlotDriver z) (s : Slot) := u s • F.lamp s V.q

lemma box_cold (u s) : (V.cold u s).box amplitude :=
  (F.lamp_box s V.ns).move _

variable {V} {u : SlotDriver z} {s : Slot} {p : HPrime}

lemma Backed.launch (h : V.Backed u) (d : Landing z s p .canon) :
    V.launch d = z.main.dyHome s p .canon (V.cold u s) :=
  ((Caravan.taxi h d).dy _).symm

lemma Backed.reach (h : V.Backed u) {e} (r : Hold z s p e) :
    V.reach r = z.main.engrave s p e (V.cold u s) :=
  (Caravan.engrave h r.landing ..).symm

end Voice


structure Duo (F : Cab z) where
  first : Voice F
  second : Voice F

namespace Duo

variable {F : Cab z} (D : Duo F)

def tag (j : ℤˢ) : Duo F := ⟨D.first.tag j,D.second.tag j⟩

lemma untag (j) : (D.tag (-j)).tag j = D := by
  simp [tag,Voice.untag]

def signal (H : Slot) (p : HPrime) :=
  Signal (F.ret D.first.q) H p ∧ Signal (F.ret D.second.q) H p

def Backed (u v : SlotDriver z) :=
  D.first.Backed u ∧ D.second.Backed v

variable {H L T : Slot} {p : HPrime} {k : ℕˢ} (a : Arrival z L T H p k) (hp : InPacket p)
local notation "γ" => z.main.G.res gS.v
local notation "Ω" => z.main.G

def cold (u v : SlotDriver z) (L : Slot) :=
  (D.first.cold u L).nd (D.second.cold v L)

def lowSq (a : Arrival z L T H p k) (hp : InPacket p) :=
  (D.first.low a hp).nd (D.second.low a hp) ^ 2

def highSq (a : Arrival z L T H p k) (hp : InPacket p) :=
  (D.first.high a hp).nd (D.second.high a hp) ^ 2

def reach {e} (r : Hold z H p e) :=
  (D.first.reach r).nd (D.second.reach r)

lemma reach_mod {e} (r : Hold z H p e) : D.reach r ≼ₐ[γ] 1 :=
  nd_mod (by trop only) (D.first.box_reach r) (D.second.box_reach r)

lemma reach_nonneg {e} (r : Hold z H p e) : 0 ≤ D.reach r := nd_nonneg ..

lemma low_mod :
    (D.first.low a hp).nd (D.second.low a hp) ≼ₐ[γ] 1 :=
  nd_mod (by trop only) (D.first.box_low a hp) (D.second.box_low a hp)

lemma cross (s : D.signal H p) :
    D.lowSq a hp =ₐ[γ] (D.tag k).highSq a hp :=
  Mist.nd_sq (D.first.cross a hp s.1) (D.second.cross a hp s.2) (D.low_mod a hp)

lemma low_cold {u v} (b : D.Backed u v) :
    D.lowSq a hp ≤ₐ[γ] D.cold u v L ^ 2 := by
  unfold lowSq cold
  apply acoustic (a:=1) _ _ a.factor.1 (D.low_mod a hp)
    (nd_mod (by trop only) (D.first.box_cold ..) (D.second.box_cold ..))
  · rw [one_mul,Voice.low,Voice.low,← Hom.energy_eq,b.1.launch,b.2.launch]
    exact a.pair.energy_low ..
  · exact volumeUnit_pos _
  · rw [one_mul, div_self (volumeUnit_pos _).ne']
    exact AlmostEq.refl _

lemma low_thick {T' H'} (a' : Arrival z L T' H' p k) (le : T ≤ T') :
    D.lowSq a hp ≤ₐ[γ] D.lowSq a' hp := by
  unfold lowSq
  apply acoustic (volumeUnit_pos _) a'.factor.2 a.factor.1 (D.low_mod a hp) (D.low_mod a' hp)
  unfold Voice.low
  rw [← Hom.energy_eq,← Hom.energy_eq]
  exact a.pair.energy_thick a'.pair le
    ((a.pair.settled _).smul _) ((a.pair.settled _).smul _)
