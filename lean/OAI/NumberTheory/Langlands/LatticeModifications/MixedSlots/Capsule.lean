module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Piece
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.CategoryTheory.Langlands.WindowTensor

/-!
# Capsule on the stack of block registers

For the force:tail pressure proof (mixed slots). The actual rectangles
are in `Rectangle`; the objects here feed into cost envelopes via the
block cuts at generic recession. As in `CampusConcert`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open CategoryTheory.Langlands

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

namespace Trial

variable (a : Trial w) {K : LabelKit} {R : RateAtlas K}

abbrev partLab (R : RateAtlas K) (i : a.I) (b : w.B) := (a.r b).lab R ⊤ (w.badges b) i

abbrev lab (R : RateAtlas K) (i : a.I) := stack (a.partLab R i) Finset.univ

def viewport : Viewport a.U where
  width _ := 1
  width_pos _ := zero_lt_one
  W := a.W
  W_pos := a.positive
  wide H := a.grows.eventually (eventually_ge_atTop (1 * H))

variable [GenericKit.{0}]

section
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

abbrev partCut (D : Vox R p C) (i : a.I) (x : a.Pose i) (b) : D.cuts (a.partLab R i b) :=
  (a.r b).cut D ⊤ (w.badges b) i (x b)

def cut (D : Vox R p C) (i : a.I) (x : a.Pose i) : D.cuts (a.lab R i) :=
  D.weave.tuck (a.partCut D i x) _

end

def capsule {C : a.I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    (D : ∀ i, Vox R p (C i)) (q : w.B → Gears) : Capsule C a.Pose where
  bundle i := (D i).wire (a.lab R i)
  cut i := a.cut (D i) i
  mass := a.mass
  unit := a.unit q
  mass_pos := a.mass_pos
  unit_pos := a.unit_pos q

end Trial

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}

/-- One sequence of compatible scalar vocalists. -/
structure Audition (a : Trial w) (f : Fleet R p) where
  C : a.I → Ac.{0}
  [abel : ∀ i, Abel (C i)]
  [tau : ∀ i, TauDepth (C i)]
  [measured : ∀ i, Measured (C i)]
  [complete : ∀ i, LengthComplete (C i)]
  [localCore : ∀ i, LocalCore (C i)]
  [tensor : ∀ i, SemTensor (C i)]
  [tailTensor : ∀ i, TailTensor (C i)]
  [starTensor : ∀ i, StarTensor (C i)]
  [windowTensor : ∀ i, WindowTensor (C i)]
  [scalar : ∀ i, Subsingleton (Eval (C i))]
  vox : ∀ i, Vox R p (C i)
  has (i) : f.has (vox i)

namespace Audition

attribute [instance] abel tau measured complete localCore tensor tailTensor starTensor
  windowTensor scalar

variable {a : Trial w} {f : Fleet R p} (x : Audition a f)

abbrev block (b : w.B) :=
  (a.r b).capsule x.vox (f.gears ((w.key b).setup S).chassis) ⊤ (w.badges b)

abbrev capsule :=
  a.capsule x.vox (fun b => f.gears ((w.key b).setup S).chassis)

lemma mass (i) : x.capsule.mass i = ∏ b, (x.block b).mass i := by
  simp only [capsule, Trial.capsule, Trial.mass, block, Station.capsule, Reserve.top_mass]

lemma unit (i) : x.capsule.unit i = ∏ b, (x.block b).unit i := by
  simp only [capsule, Trial.capsule, Trial.unit, block, Station.capsule, Reserve.top_unit]

end Audition
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
