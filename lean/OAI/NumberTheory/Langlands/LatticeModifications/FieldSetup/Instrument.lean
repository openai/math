module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Span
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Inlay
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.Pose

/-!
# The auxiliary shutter
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix
variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

def auxBeat (i : S.clock.Aux) (d : S.Dial) (u : ℝ) (r : Fin (S.aux.dim i + 1)) : ℕ :=
  (if r.val = 0 then
    if u ≤ d.a₁ i then 1 else 0
   else if u ≤ d.a₂ i then 1 else 0)
  + if u ≤ d.extra (.inr i) then d.power (.inr i) else 0

/-- Exposure magazine of auxiliary panel `i`, with basis from a
stave over `A` and calibration clock `d`. -/
def instrument {A : Type} [CommRing A] (i : S.clock.Aux)
    (e : A →+* S.E) (B : Gauge (S.aux.dim i + 1) Unit A)
    (d : S.Dial) (j : ℝ) : S.Viol (S.Idx (some i)) where
  Λ := Scope.Plate.auxΛ d i
  lo := shutter - j
  hi := d.a₂ i - j
  basis u := if u + j ∈ Set.Ioc (d.a₁ i) (d.a₂ i)
    then MGL.contragredient (Gauge.map e B ())
    else 1
  power u := S.auxBeat i d (u+j)

variable {S}

section
variable {p : Nat.Primes} {l : S.Scope p} (q : l.Quake)

def Scope.Quake.beater {A : Type} [CommRing A] (i : S.clock.Aux)
    (f : A →+* AinfC p) (B : Gauge (S.aux.dim i + 1) Unit A) :
    Gauge (S.aux.dim i + 1) Unit (FrameC p) :=
  let m : Step (S.aux.dim i + 1) Unit := (q.profile false).step (.inr i)
  Gauge.map (algebraMap (AinfC p) _) (Gauge.map f B) *
    m.diag (q.tag (.inr i)).z

end

class InstrumentLaw (S : FieldSetup F) : Prop where
  step {A : Type} [CommRing A] (i : S.clock.Aux)
    (e : A →+* S.E) (B : Gauge (S.aux.dim i + 1) Unit A)
    (d : S.Dial) (j : ℝ) :
    (S.instrument i e B d j).Step
  reads {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s}
    {A : Type} [CommRing A] {i : S.clock.Aux}
    {e : A →+* S.E} {f : A →+* AinfC p} (B : Gauge (S.aux.dim i + 1) Unit A)
    {t : S.clock.Color} (w : S.clock.Variant) (j : ℝ)
    (x : q.Site s) :
    S.Inlay l e f →
    q.tag (.inr i) = Coil.beta p →
    S.clock.Basic t →
    S.AuxSpans p t i →
    x.string.aux i = Coset.mk _ (q.beater i f B) →
    (S.instrument i e B (S.dial t w) j).Reads l (x.path (S.dial t w) (some i) j)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
