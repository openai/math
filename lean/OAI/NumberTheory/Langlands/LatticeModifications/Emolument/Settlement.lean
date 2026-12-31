module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Rates
public import OAI.NumberTheory.Langlands.LatticeModifications.Spark.Purse

/-!
# Year earnings criterion

The signature tying an annual *gear plate* (a cut on the positive word
in the spark book) to sparse physical envelope on that word. The plate
thus represents actual paid sections, before later transport to the
viewing apparatus (lamp).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open CategoryTheory.Langlands

open Filter

open Supply Mirror Custodian
open scoped Ac
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {I : Type}
  {D : Vox R p C} {z : I → Badge → ℕ} {g : I → Gear} {b : ∀ i, Book (g i).N Badge}
  (U : UFrame I)
  (k : ∀ i, Spark S D (z i) (g i) (b i))
  (T : I → Terrain l y) (q : Fuel) (A : Badges)

-- Some definitions carry k as a phantom (so D, g, z are inferred).

/-- Offer placement in this epoch, in the spark width. -/
def field (h : ∀ i, (T i).poses A → ℝ) :=
  let _ := k
  bids U D T q.gears (fun i => A.withZoom (z i)) (fun i => (g i).c.W) h

abbrev Paper (i : I) := let _ := k; Sb (win (g i).c.W (D.parcel S (A.withZoom (z i))))

def native : ∀ i, Paper k A i :=
  fun i => genRed _ ((k i).seed A)


/-- Express physical window cuts in gear, still on ambient wire. -/
def dual (B : ∀ i, Paper k A i) : Epic.Plate g (fun i => (k i).amb.v A) :=
  fun i => ((k i).stamp A).sp (B i)

def pre (E : Epic.Plate g (fun i => (b i).v A)) :
    Epic.Plate g (fun i => (k i).amb.v A) :=
  fun i => ((g i).c.ev.map ((k i).send A)).pull (E i)

/-- Gear volume unit is amplitude times d_A. -/
def cash (i : I) :=
  1 * (((k i).stamp A).factor * (T i).unit q.gears (A.withZoom (z i)))

def under (V V' : Epic.Plate g (fun i => (k i).amb.v A)) : Prop :=
  Tendsto (fun i => gap (V i) (V' i) / cash k T q A i) U.f (nhds 0)

/-- A book plate E is paid at prices h if there is a witness B for
the sparse offer envelope at h,

* lying inside the native reduction; and
* after dual transport to the gear's ambient wire, equal (modulo
  negligible length) to the preimage of E.
-/
def Settles (h : ∀ i, (T i).poses A → ℝ) (E : Epic.Plate g (fun i => (b i).v A)) :
    Prop :=
  ∃ B, (field U k T q A h).Envelope B ∧
    B ≤ native k A ∧
    under U k T q A (dual k A B) (pre k A E) ∧
    under U k T q A (pre k A E) (dual k A B)

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
