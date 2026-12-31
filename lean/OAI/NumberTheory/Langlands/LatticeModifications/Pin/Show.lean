module

public import OAI.NumberTheory.Langlands.LatticeModifications.SeedRadial
public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Request
public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.RayBeam.BeamDir

/-!
# Local pricing setup
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin
open Real FieldSetup

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

/-- Common pin-band setup at one location. -/
structure Show (q : l.Quake) (s : Bool) (t : S.clock.Color) (m : Micro) (u : ℝ) where
  w : S.Reading
  X : q.Loupe w
  B : ℝ
  g : ℝ
  width : ℝ
  z : S.clock.Osc → ℝ
  hm : m.Giant
  hu : 0 < u
  hb : m.Wrap B
  hg : m.Wrap g
  hw : m.Wrap width
  hz : ∀ i, z i ∈ Set.Icc 0 (u*B)
  ht : Ticking S.clock B t
  has : Available X s t m u z (u*g) width

namespace Show
variable (A : Show q s t m u)

abbrev Owned (i : S.clock.Osc) := A.w i.1 = s

abbrev rows := seats A.z (u * A.g)

abbrev band := request S.clock t A.z (u * A.g)

lemma gap_pos : 0 < u * A.g := mul_pos A.hu A.hg.pos

variable {A} {d : S.clock.Osc → ℝ}

lemma row_nonneg (h : d ∈ A.rows) (i) : 0 ≤ d i :=
  (A.hz i).1.trans (h.1 i)
lemma row_le (h : d ∈ A.rows) (i) : d i ≤ A.z i + u * A.g / 2 :=
  h.2 i

variable (A)

lemma tick (i) : (A.B)⁻¹ ≤ clock S.clock t i ∧ clock S.clock t i ≤ A.B := A.ht i

lemma op (i j) {r} (hr : 0 < r) : (A.band i j r).Open :=
  request_open hr (add_pos_of_nonneg_of_pos (A.hz i).1 A.gap_pos)

lemma cap_le (i) {j} (hj : 0 ≤ j) (r) :
    (A.band i j r).cap ≤ u * m.lg := by
  have hz := A.hz i
  have lo := (request_lo_le (t := t) (z := A.z) (g := u*A.g) (i := i)
    (r := r) hj).trans (A.ht i).2
  rw [cap,request_depth]
  growth [hz.1,hz.2,A.hu,A.hg,A.hm,A.hb,lo]

/-- Test through a relative arch jitter; exact depths optional. -/
structure Test (y : q.Pair) (d : S.clock.Osc → ℝ) (exact : Prop) : Prop where
  mem : d ∈ A.rows
  pitch : Pitched p d
  shell : y ∈ A.X.shell d
  close : Close S m A.X.center.label y.label
  target : exact → Target A.X y d

end Show

/-- The sampled song (full row family). -/
abbrev song (s : Bool) (t : S.clock.Color) (j : m.Leaf) (y : q.Pair) :=
  (y.site s).songs t m j

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {D : Vox R p C} {x : Chip}
variable (D)

abbrev voice (s : Bool) (t : S.clock.Color) (j : m.Leaf) (y : q.Pair) :=
  D.vibe (song s t j y)

/-- Probe state space for a row. -/
abbrev Hall (S : FieldSetup F) (D : Vox R p C) {j : m.Leaf} (r : S.chassis.Row m j) :=
  R.Family D.geo (m.equip (S.chassis.Axis m j r))

/-- Compatibility of a ticket on all clear samples that pass the depth test.
At test depths the row direction hears. -/
def Show.Admit (A : Show q s t m u) (D : Vox R p C) (x : Chip)
    {j : m.Leaf} (r : S.chassis.Row m j) (i : S.clock.Osc)
    {J} (T : Ticket m u J (Hall S D r)) : Prop :=
  ∀ {y : q.Pair} {d exact}, A.Test y d exact → D.ClearSong x (song s t j y) →
    T.Heard ((voice D s t j y).row r).dir (d i) exact

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
