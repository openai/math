module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Tempo
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Appointment

/-!
# A sector fee on the edge of a Salary window
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Pillar Filter

variable {σ : Type}

/-- The sectors tilted by the change of price have mass at most
`gross − s`. More precisely they can be covered up to an arbitrarily
small price tolerance by such tails. -/
def Edge (O : Orchard σ) (x : σ → ℝ) (a b : O.Fee) (s : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ F : O.Fee, O.Tail x a F (O.gross x - s) ∧
      ∀ i, b i + δ < a i → F i = 1

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

/-!
# Fee input: posed post and resource inequality

Use constant apertures only. Formulae in terms of the actual tester
width and aperture interval (`w`, `j`). Chamber width uses mount's
`nominal`, i.e. aperture overhead is removed here, before pigment.
 -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Peak PIT Supply Wall Lab Pillar Filter
open scoped Topology

variable {r : Wall.Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {k : v.Pick}

def form (v : Arena S B) (w : Qty) (j : ℚ) (f : v.m.Q.Yaw) : v.m.Q.ι → ℝ :=
  qr (v.m.tag ((v.F.pack w, j), f))

def hue (v : Arena S B) (w : Qty) (j : ℚ) : Wing v.F → ℝ :=
  v.m.nominal (v.st.here w,j)

def wide (v : Arena S B) (w : Qty) (j : ℚ) : Prop := v.m.Room (hue v w j)

def beam (v : Arena S B) (w : Qty) (j : ℚ) (f : v.m.Q.Yaw) : Prop :=
  wide v w j ∧ v.m.Q.Silver (form v w j f)

/-- Pose at pick. -/
def pigment (a : Arena.Month P k) (w : Qty) (j : ℚ) :=
  a.price.pigment (hue v w j)

/-- Resources promised by pick. -/
def Full (a : Arena.Month P k) (w : Qty) (j : ℚ) (b : ℝ) : Prop :=
  wide v w j → a.q.rate * (a.q.W * a.O.gross (pigment a w j)) = b

/-- Fare from f to g. -/
def Fare (a : Arena.Month P k) (w : Qty) (j : ℚ)
    (f g : v.m.Q.Yaw) (d : ℝ) : Prop :=
  beam v w j f → beam v w j g →
  a.fee g ≤ a.fee f ∧ ∃ s, a.q.rate * (a.q.W * s) = d ∧
    Edge a.O (pigment a w j) (a.fee f) (a.fee g) s

def Area (P : v.Envelope L) (p : ℝ) : Prop :=
  Tendsto (fun t => ∑' m, P.area t m) v.U.f (𝓝 p)

lemma width_form (v : Arena S B) (w : Qty) (j : ℚ) (f : v.m.Q.Yaw) :
    v.m.Q.width (form v w j f) = hue v w j := by
  rw [form,← v.m.tag_qr]
  rfl

lemma wide.pos {w j} (h : wide v w j) : 0 < j :=
  Rat.cast_pos.1 (Mount.Room.pos h)


abbrev lease (P : v.Envelope L) :=
  P.spectrum.lease Arena.Envelope.selection v.st

structure Wages [Serre.Available.{0}] (a : Arena.Appointment P) (p : ℝ) : Prop where
  total {w j b} :
    (∀ k, Full (a.month k) w j b) → Total v P.reader w j (p*b)
  wakes {w j f g d} :
    (∀ k, Fare (a.month k) w j f g d) → Wakes v (lease P) P.reader w j f g (p*d)

/-- Payment theorem provided polish and the picker months. -/
class WageAPI [Serre.Available.{0}] : Prop where
  wages {r : Wall.Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
    {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
    {a : Arena.Appointment P} {p} :
    P.Polish → v.m.Good → (∀ k, (a.month k).Valid) → Area P p → Wages a p

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
