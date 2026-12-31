module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Page
public import OAI.NumberTheory.Langlands.LatticeModifications.Sew

/-!
# Challenge with a battery

Positive-rank amplifier. Reading even through arbitrary split
vacua on amplified packets; divide costs by rank. This gives
content to amplifier-independent split reading even when the
amplification would be much too large, or too small, for faithful
reading by the original appointment currency.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut

open PIT FullTest Supply Filter Impeller

open scoped Ac Topology

variable {I : Type} {M : Machine I}

section Amplify

variable (E : Battery M) (a : Batch M.N) (i : I)

/-- Amplify by tensoring the auxiliaries on the right by E. -/
@[implicit_reducible]
def amp : Batch M.N := fun i =>
  ⟨(a i).idx, fun j => ⟨((a i).term j).g, ((a i).term j).aux ⊗ₒ E i⟩⟩

def adapter (j : (a i).idx) :
    IsoA (M.base i ((a i).term j) ⊗ₒ E i) (M.base i ((amp E a i).term j)) :=
  (Posture.refl _).extend (Posture.refl _) (M.R i)

def ampSource :
    Cable (fun j => M.base i ((a i).term j) ⊗ₒ E i) (M.value a i ⊗ₒ E i) :=
  (Cable.bp _).map (tRight (E i))

def ampDest :
    Cable (fun j => M.base i ((a i).term j) ⊗ₒ E i) (M.value (amp E a) i) :=
  (Cable.bp _).via (adapter E a i)

def wireAmp := (ampSource E a i).iso (ampDest E a i)

/-- From lit amplified wire at the year to glow of amplified packet. -/
def glowAmp (p : Lamps M) :
    IsoA ((p i).eval (M.value a i ⊗ₒ E i)) (glow p (amp E a) i) :=
  (p i).eval.iso (wireAmp E a i)

end Amplify

section Cost

variable (U : UFrame I) (p : Lamps M) (E : Battery M)

/-- Cost measured in battery units. -/
def Tiny (X : ∀ i, (p i).C) : Prop :=
  Tendsto (fun i => (p i).ν (X i) / (M.bench i).rank (E i)) U.f (𝓝 0)

def Coincide {X : ∀ i, (p i).C} (L H : ∀ i, Sb (X i)) : Prop :=
  Tiny U p E (fun i => (L i).defect (H i)) ∧
  Tiny U p E (fun i => (H i).defect (L i))

/-- Damage negligible in battery units. -/
def Harmless {X Y : ∀ i, (p i).C} (g : ∀ i, Mor (X i) (Y i)) : Prop :=
  Tiny U p E (fun i => (g i).ker.obj) ∧
  Tiny U p E (fun i => (g i).range.quot)

variable {a q : Batch M.N}

def Normalized (f : Tape M (amp E a) (amp E q)) : Prop :=
  (∀ᶠ i in U.f, 0 < (M.bench i).rank (E i)) ∧ Harmless U p E (f.map p)

/-- Pay in from the challenger BP, follow the tape, then go to lit amplified wire. -/
def collect (f : Tape M (amp E a) (amp E q)) (i) :=
  redeem p i f ≫ₐ (glowAmp E q i p).inv

end Cost

open Emission Oriel EyeYear

section Year

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {m : T.Records}
    {q : Batch (x.machine m).N}

/-- Amplified split reading:

Push forward the BP plan of plate R on the amplified challenger packet;
get exactly the amplified wage in the currency of battery units — i.e.,
normalize even the comparison of cuts by the battery rank. -/
structure Ratifies (h : Ok U m q) (R : Plate (x.lamp m)) (E : Battery (x.machine m))
    {a} (f : Tape (x.machine m) (amp E a) (amp E q))
    (wage : Sb (vault U m h)) : Prop where
  harmless : Harmless U (x.lamp m) E (collect (x.lamp m) E f)
  intact (ξ) : (step x U).sub _ ξ = wage →
    Coincide U (x.lamp m) E
      (fun i => (collect (x.lamp m) E f i).push (plan _ _ i R))
      (fun i => (x.lamp m i).wr (ξ i) (E i))

end Year

class CatalystLaw : Prop where
  ratifies [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
      {d : ℚ} {w : Qty} {y : Col → ℝ} {g : I → Marker}
      {q : Batch (x.machine m).N} {r : Receipts (x.machine m) q}
      {P R : Plate (x.lamp m)} {a E}
      {f : Tape (x.machine m) (amp E a) (amp E q)} :
    let t := {m.station U F with pad := d}
    Aboard t (x.lamp m) → (∀ i, (x.lamp m i).Balanced) →
    Spark t w y g q → Receipts.Valid U r →
    Fair t w y g P →
    Spark t w y g a → Plain U a → Normalized U (x.lamp m) E f →
    Trial t g a P R →
    ∀ h : Ok U m q, Ratifies h R E f (price P r h)

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut
