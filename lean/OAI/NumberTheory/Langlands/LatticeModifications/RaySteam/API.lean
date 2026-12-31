module

public import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.Public
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StagePi
public import OAI.NumberTheory.Langlands.Pivot

/-!
# Interfaces in the proposed proof of `Fee`

The finite-stage analogue of `Fee` is `Press`. Here one has actual
states before the extraction step. The goal is a pairing after
extraction. The plan is:

* Split a short initial segment of the geodesic **from a sensor** to
  the digit (`Slit`).
* Replay that split before extraction (`Layout.short`), to use the
  row deficit bounds for a first-order lower bound on joint Busemann.
  Its convexity should propagate that lower bound all along the segment.
* Convert the propagated bound to a distance estimate (`Steam`).
* Use the same with zero sensor and polarize. The pairing before
  extraction is accounted for exactly (`Layout.pair`).

This file only gives specifications.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.RaySteam

open Lab EN Compression

/-- For a dense set of sensor parameters the initial motion towards the
digit can be approximated, to first order along a sequence, by tensors
of row states. Each row state is a longitude translate of a narrowly
capped state. -/
def Slit : Prop :=
  ∀ {I : Type} [Fintype I] {D : I → ALab finiteKit}
    {H : Geo finiteKit} {w T : ℝ} {x : State H (ALab.fpi D).lab},
    Good H w → 0 < T → Caps (.fpi D) x 0 T → Emits (.fpi D) x x →
    hBox I T ⊆ closure
      {h | h ∈ hBox I T ∧
        ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε →
          ∃ s ∈ Set.Ioc (0 : ℝ) a, ∃ z : ∀ i, State H (D i).lab,
            (∀ i, Caps (D i) (z i) 0 (s * T)) ∧
            dist (interp (sensor H (.fpi (labels D)) h) x s)
              (tensPi (.fpi (labels D)) fun i => warm (z i) ((1 - s) * h i)) ≤ ε * s}

/-- Distance estimate: test a ready state `X` against a state `y`
(tensor of auxiliary sensors with a test `m` on the message factor).
Predict the squared distance by the one on the message factor after
extracting from `X`, plus the squared distance on auxiliary factors
with `X` replaced by prescribed anchors (`fin`). Assume a lower bound
on joint Busemann on the geodesic. This Busemann uses motion in the
positive anchor direction in catalyst and negative in noise
(see `ActAPI.joint_spec`). -/
def Steam : Prop :=
  ∀ {I : Type} [Fintype I] {a n : I → ALab finiteKit}
    {A N : ALab finiteKit} (pa : Parts A.lab (labels a)) (pn : Parts N.lab (labels n))
    {M : Lab finiteKit} {H : Geo finiteKit} {w T b : ℝ} {h : I → ℝ}
    {m : State H M} {X : State H ((A.lab.prod N.lab).prod M)},
    let η := joint H A.lab N.lab M
    let aux := sensor H pa h ⊗ₑ sensor H pn h
    let fin := (0 : State H A.lab) ⊗ₑ anchor H N.lab T
    let y := aux ⊗ₑ m
    let e := T ^ 2 * b
    let d := dist m (extract T X)
    Good H w → 0 < T → 0 ≤ b → h ∈ hBox I T →
    Parts.IsAdd A a pa → Parts.IsAdd N n pn →
    Ready A N T X →
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 - s) * η.busemann 0 y + s * (T * rate H N.lab - T * b) ≤
        η.busemann 0 (interp y X s)) →
    |d ^ 2 - (dist y X ^ 2 - dist aux fin ^ 2)| ≤
      10000 * √e * (d + √e)

/-- These data relate digit state `x` to an "unextracted" state `X`,
on catalyst × noise × message labels grouped as here. In `short`
each small-fraction split candidate for the digit has witnesses on
these larger labels, with controlled deficits and preserving the
approximation distance in `Slit`. See also `pair` for how pairings here
use the digit pairing plus background (including noise). -/
structure Layout {I : Type} [Fintype I] {H : Geo finiteKit} {A N : ALab finiteKit}
    (a n : I → ALab finiteKit)
    (pa : Parts A.lab (labels a)) (pn : Parts N.lab (labels n))
    (D : I → ALab finiteKit) (M : I → Lab finiteKit)
    (T : ℝ) (B ℓ : I → ℝ) (x : State H (ALab.fpi D).lab)
    (X : State H ((A.lab.prod N.lab).prod (.fpi M))) : Prop where
  pa_add : Parts.IsAdd A a pa
  pn_add : Parts.IsAdd N n pn
  ready : Ready A N T X
  pair (h : I → ℝ) :
    pairing X (sensor H ((pa.prod pn).prod (.fpi M)) h) =
      pairing x (sensor H (.fpi (labels D)) h) +
      ∑ i, h i * (ℓ i + T * rate H (n i).lab)
  short :
    let p := (pa.prod pn).prod (.fpi M)
    let q := Parts.fpi (labels D)
    ∃ c ∈ Set.Ioc (0 : ℝ) 1, ∀ s ∈ Set.Ioc (0 : ℝ) c,
    ∀ z : ∀ i, State H (D i).lab, (∀ i, Caps (D i) (z i) 0 (s * T)) →
    ∃ Y : ∀ i, State H (((a i).lab.prod (n i).lab).prod (M i)),
      (∀ i, deficit (s * T) (Y i) ≤ s * T * B i) ∧
      ∀ h : I → ℝ,
        dist (interp (sensor H p h) X s) (tensPi p fun i => warm (Y i) ((1 - s) * h i)) =
        dist (interp (sensor H q h) x s) (tensPi q fun i => warm (z i) ((1 - s) * h i))

def Seam : Prop :=
  ∀ {I : Type} [Fintype I] {a n : I → ALab finiteKit}
    {A N : ALab finiteKit} {pa : Parts A.lab (labels a)} {pn : Parts N.lab (labels n)}
    {D : I → ALab finiteKit} {M : I → Lab finiteKit}
    {H : Geo finiteKit} {w T : ℝ} {B ℓ : I → ℝ} {x : State H (ALab.fpi D).lab}
    {X : State H ((A.lab.prod N.lab).prod (.fpi M))},
    Good H w → 0 < T → (∀ i, 0 ≤ B i) →
    Caps (.fpi D) x 0 T → Emits (.fpi D) x x →
    Layout a n pa pn D M T B ℓ x X →
    Quote D M T B ℓ x (extract T X)

/-- Like `Fee` at finite stages. We assume full boxes; use deficit
before taking the trials limit; set the row background coefficient
to raw longitude at zero digit, less duration times noise rate. -/
def Press : Prop :=
  ∀ {I ι : Type} [Fintype I] [Fintype ι]
    {H : Geo finiteKit} {w : ℝ}
    {M : I → Lab finiteKit} {D : I → ALab finiteKit}
    {m : ∀ i, Msg ι Unit (M i)} {J : ∀ i, Mark ι Unit (D i)}
    {s : I → Stage ι Unit}
    {T : ℝ} {B : I → ℝ} {x : State H (ALab.fpi D).lab},
    Good H w → (∀ i, (m i).Valid) → (∀ i, (J i).Valid) →
    (∀ i, (m i).smooth = none) →
    (∀ i, (s i).Valid (m i) (J i)) → (∀ i, (s i).Full (m i).σ) →
    0 < T → (∀ i, 0 ≤ B i) →
    (∃ a : ℝ, 0 < a ∧ ∀ S ∈ Set.Ioc (0 : ℝ) a,
      ∀ i (z : State H (D i).lab), Caps (D i) z 0 S →
        deficit S ((s i).input (m i) (J i) S z) ≤ S * B i) →
    Caps (.fpi D) x 0 T → Emits (.fpi D) x x →
    Quote D M T B (fun i =>
      lon ((s i).input (H := H) (m i) (J i) T 0) - T * rate H (s i).b.noise.lab) x
      (extract T ((Stage.pi s).input (Msg.pi m) (Mark.pi J) T x))

end OAI.NumberTheory.Langlands.LatticeModifications.RaySteam
