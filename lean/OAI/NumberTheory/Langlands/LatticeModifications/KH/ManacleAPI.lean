module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiosk
public import OAI.NumberTheory.Langlands.Cloud.CloudScalar

/-!
# Manacle: joints and slits of plates through actual currency

Through KH activation. At one Actual bare room, one record, one total positive
width (color quantities). The marker test is the ordinary one at the KH station.

* `Shown` ribbons: eligibility on literal plans. Closed under joins. Certificates
  issued from vestings.
* `plateAt` high of a ribbon, released at constant width `W`.
* `plateS` slit: push along `slitScalars` (depth `t` action in the lamp).
* `Cuff`: joint pays for the meet whenever two plates have full sum;
  slit is as thick in its scalar sleeve as possible (knot); exact-sequence
  law for successive slits; issued plate is accurate on pullback,
  so by slit threading (`Slit`), even after necking.
* `Manacle`: activation API (assumed here; promised on Permits).

In `joint` one needs full sum on-specialization; but the joint ribbon
used is the **generic sup**, not an aftereffect at width. The yaw-zero
convention is important, hence `Shown` includes normalization there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

attribute [local instance] Podium.minusQ

variable (h)
variable (r : ((m.script S).theme I).Records)

abbrev plateAt (W : ℝ) (o : I → Ribbon m.outpost S) (z : ℚ) :=
  XP.brow (h.narrow (fun _ => W) o) r z

abbrev slitScalars (W t : ℝ) :
    Scalars ((h.plate.film.years (fun _ => W)).lamp r) :=
  fun _ => m.A.op.scalar (Cloud.normalize W) t

abbrev plateS (W t : ℝ) (o : I → Ribbon m.outpost S) (z : ℚ) :=
  (plateAt h r W o z).push (slitScalars h r W t)

lemma plateS_zero (W o z) : plateS h r W 0 o z = plateAt h r W o z := by
  funext i A
  change ((m.A.op.scalar _ _).app _).push _ = _
  erw [m.A.op.scalar_nonpos _ le_rfl]
  exact Mor.aid_push _

lemma plateS_add (W) {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (o z) :
    plateS h r W (t + d) o z = (plateS h r W t o z).push (slitScalars h r W d) := by
  funext i A
  change ((m.A.op.scalar _ _).app _).push _ = _
  erw [m.A.op.scalar_add _ ht hd, Mor.seq_push]
  rfl

lemma slit_compat (W d) (i) :
    ((h.plate.film.years (fun _ => W)).lamp r i).Compatible (slitScalars h r W d i) :=
  fun X Y => (m.A.op.scalar_wr_eval _ d X Y).symm


/-- Shown ribbon at a given total width yaw and palette: it respects
the literal plan up to negligible relative loss. Testing on ordinary
markers; used under Held to guarantee eligible and calibrated records. -/
def Shown (_ : m.Warranty s l H) (U : UFrame I) (g : Face)
    (r : ((m.script S).theme I).Records)
    (x : Qty) (o : I → Ribbon m.outpost S) (z : ℚ) : Prop :=
  (z = 0 → ∀ i w, o i 0 w = ⊥) ∧
  ∀ {A n}, OrdMark (r.station U g) x A n →
    Tendsto (fun i =>
      let w := wordAt (r i) (A i)
      gap (o i z w) ((r i).plan w) * (B.fuel S).ribbon w / (r.station U g).unit n i)
      U.f (𝓝 0)


/-- Joint-image and slit-income certificates at any fixed real width. -/
structure Cuff (h : m.Warranty s l H) (U : UFrame I) (g : Face)
    (r : ((m.script S).theme I).Records) : Prop where
  bottom x z : Shown h U g r x ⊥ z
  empty x W z : OrdLE (r.station U g) x ⊤ (plateAt h r W ⊥ z)
  sup {x a b z} : Shown h U g r x a z → Shown h U g r x b z →
    Shown h U g r x (a ⊔ b) z
  joint {x W a b z} : Shown h U g r x a z → Shown h U g r x b z →
    let le := OrdLE (p := (h.plate.film.years (fun _ => W)).lamp r) (r.station U g) x
    let p := plateAt h r W a z
    let q := plateAt h r W b z
    let j := plateAt h r W (a ⊔ b) z
    le ⊤ (p ⊔ q) → le (p ⊓ q) j ∧ le j (p ⊓ q)
  knot {x W t a z} : Shown h U g r x a z → 0 ≤ t → t < W →
    let s := plateS h r W t a z
    let k := plateAt h r W a z ⊓ PIT.Plate.push ⊤ (slitScalars h r W t)
    OrdLE (r.station U g) x s k ∧ OrdLE (r.station U g) x k s
  stepPair {x W t d e a z} : Shown h U g r x a z → 0 ≤ t → 0 < d → 0 < e → t + d + e = W →
    let p := plateS h r W t a z
    let δ := slitScalars h r W d
    let k := p ⊓ PIT.Plate.pull ⊥ (slitScalars h r W e)
    OrdLE (r.station U g) x k (p.push δ) ∧ OrdLE (r.station U g) x (p.push δ) k
  pre {x a z A n} : Shown h U g r x a z → OrdMark (r.station U g) x A n → ∀ W,
    Tendsto (fun i =>
      rdist (preHigh (o := m.outpost) (P := h.plate) (r i) W
        (h.narrow (fun _ => W) a i) z (A i))
        (h.tag (r i) W (A i) (a i z _)) / (r.station U g).unit n i) U.f (𝓝 0)


variable [Serre.Available.{0}]

structure Manacle (D : Daylight S) (h : m.Warranty s l H) : Prop where
  cuff {I : Type} {U : UFrame I} {d : Deck U} {y} {T : I → Terrain l y}
      {t f g r e} :
    Held (o := m.outpost) h.plate d T t f g r e → Cuff h U g r
  shown {I : Type} {U : UFrame I} {d : Deck U} {y} {T : I → Terrain l y}
      {t f g r e H' a R} {site : Site R} {o x z} :
    Held (o := m.outpost) h.plate d T t f g r e →
    Vested (o := m.outpost) D H' d T f g a site o → XP.Live g a x z →
      Shown h U g r x o z

end OAI.NumberTheory.Langlands.LatticeModifications.KH
