module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ZephyrMark
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Capital

/-!
# Era wages at a horizontal position

[R] in W dossier: the paid Plate's positive test is
arithmetic annihilation. First credential.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply KH Filter PIT
open scoped _root_.Topology Ac
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S} {P : Pulp W}
  {I : Type} {U : UFrame I} {m : (P.seat.script.theme I).Records}
  {f : Face} {o : P.seat.Opals} {q : ℚ}

variable [Reamp.{0}]

/-- The prevailing wages at strictly ordinary tests of an appointment.

Nominal currency=N, the station unit. Amounts in
nominal currency are charged on the paid-Years plate.
Intrinsic cost unit=T, geometric at appointment terrain, is
before dressing. That's the saturation unit at this position.
N and T calibrate by ribbon (dressing currency)
and appointment displacement.
-/
structure Wallet (P : Pulp W) (U : UFrame I) (m : (P.seat.script.theme I).Records)
    (f : Face) (o : P.seat.Opals) (q : ℚ) : Prop where
  capital : Capital P.seat.tailor W.shop
  sound : ∀ᶠ i in U.f, (m i).Sound
  unit {x A n} : OrdMark (m.station U f) x A n → ∀ᶠ i in U.f,
    let w := word (m i) (A i)
    (m.station U f).unit n i = P.vol * (W.bg.fuel S).ribbon w * P.t.unit W.bg.gears w
  gem {z x A n} : OrdMark (m.station U f) x A n → XP.Live f q x z →
    ∀ᶠ i in U.f, o.gem z (word (m i) (A i)) = o z (word (m i) (A i))
  gap {z x A n} : OrdMark (m.station U f) x A n → XP.Live f q x z →
    Tendsto (fun i =>
      let w := word (m i) (A i)
      gap (o z w) ((m i).plan w) / P.t.unit W.bg.gears w) U.f (𝓝 0)


variable {x : Qty} {A : I → Tokens} {n : I → Marker} {z : ℚ}

lemma Wallet.currency (h : Wallet P U m f o q)
    (a : OrdMark (m.station U f) x A n) (cost : I → ℝ) :
    Tendsto (fun i =>
      let w := word (m i) (A i)
      cost i / P.t.unit W.bg.gears w) U.f (𝓝 0) ↔
    Tendsto (fun i =>
      let w := word (m i) (A i)
      cost i * (W.bg.fuel S).ribbon w / (m.station U f).unit n i) U.f (𝓝 0) := by
  have pv := P.vol_pos
  constructor
  · intro g
    rw [← zero_div P.vol]
    refine (g.div_const P.vol).congr' ?_
    filter_upwards [h.unit a] with i e
    have r := (W.bg.fuel S).ribbon_pos (word (m i) (A i))
    dsimp only at e ⊢
    rw [e]
    field_simp
  · intro g
    rw [← zero_mul P.vol]
    refine (g.mul_const P.vol).congr' ?_
    filter_upwards [h.unit a] with i e
    have r := (W.bg.fuel S).ribbon_pos (word (m i) (A i))
    dsimp only at e ⊢
    rw [e]
    field_simp

/-- The paid cut, read in the section space: preimage through
the bill agrees with annihilation in currency, asymptotically. -/
theorem Wallet.debt (h : Wallet P U m f o q)
    (a : OrdMark (m.station U f) x A n) (l : XP.Live f q x z) :
    Tendsto (fun i =>
      rdist ((changeBill P.seat.tailor () W.shop (m i) (A i)).pull
              ((((P.seat.lights o I).duo f q m).hi z).cut i (A i)))
            (voucher P.seat.tailor () W.foundry _ (o z (word (m i) (A i))))
        / (m.station U f).unit n i) U.f (𝓝 0) := by
  have g := h.gap a l
  have t := (h.currency a _).mp g
  refine squeeze_zero' (Eventually.of_forall fun i =>
    div_nonneg (rdist_nonneg ..) (Scale.unit_pos ..).le) ?_ t
  filter_upwards [h.sound, a.allowed.valid, a.plain, h.gem a l] with i sound valid plain gem
  exact div_le_div_of_nonneg_right
    (gem ▸ h.capital.high_debt () o sound valid plain z) (Scale.unit_pos ..).le

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
