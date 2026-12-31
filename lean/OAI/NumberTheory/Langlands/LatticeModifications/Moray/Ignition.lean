module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Clear
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiosk

/-!
# Actual XP benefits at a unary berth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Moray

open Filigree Wall Supply KH Filter Emission PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]
  {B : Backdrop} [QLinear B.N]
  {p : Nat.Primes} {b : Foundry B S} {s : b.Shop}
  {o : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {D : Daylight S} {r : Reservoir} {c : Census}
  {I : Type} {U : UFrame I} {d : Deck U} {u : Face}

structure Split (l : S.Scope p) (v₁ v₂ v : S.FanMap) : Prop where
  sub₁ : v₁.Sub v
  sub₂ : v₂.Sub v
  disj : Disjoint (v₁.coin l) (v₂.coin l)
  union : v₁.coin l ∪ v₂.coin l = v.coin l

structure Ignition (D : Daylight S) (r : Reservoir) (c : Census)
    (h : o.Warranty s l H) : Prop where
  fuel : Fuel D r c o.outpost l
  kiosk : Kiosk D (c.emblem l) h

variable {h : o.Warranty s l H}

/-- Deck data. Allows the session to run over a wider palette `u`.
`m` is any valid Records; `e` lamp widths. -/
structure Watch (h : o.Warranty s l H) (t : Terrain l y) (f u : Face) (d : Deck U)
    (m : ((o.script S).theme I).Records) (e : I → ℝ) : Prop extends Berth t f u d where
  wide : ∀ᶠ i in U.f, 1 ≤ e i
  ok : (h.plate.film.patch (fun _ => t)).OK d m

variable {m : ((o.script S).theme I).Records} {e : I → ℝ}

omit [Serre.Available] in
lemma Watch.held (W : Watch h t f u d m e) (slot : Cove g K t f j) :
    Held (o := o.outpost) h.plate d (fun _ => t) t u f m e where
  wide := W.wide
  fits := .of_forall fun _ => W.fits
  final := W.fits
  climate := W.fits.legal.climate (.of_forall fun _ => rfl)
  winter := (W.fits.const _).seasonIn _
  under := W.under
  covers := W.covers
  ok := W.ok
  sub := W.sub
  unary := ⟨j,slot.slots⟩

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] [Serre.Available] in
lemma live_up {k a : ℚ} {x z} (h : XP.Live f k x z) (le : k ≤ a) :
    XP.Live f a x z :=
  ⟨h.white,h.nonneg,h.le.trans (mul_le_mul_of_nonneg_right le
    (Finset.sum_nonneg (fun i _ => h.white.nonneg i)))⟩

variable {P : Pantry g} {v : S.FanMap}
  {op : Ribbon o.outpost S}

namespace Pantry.Clear

lemma brilliance (clear : P.Clear D r K t f j v op)
    (serve : Ignition D r c h) (W : Watch h t f u d m e)
    {a : ℚ} (ha : a ∈ Set.Ioo 0 (P.rate D K)) :
    XP.Brilliance (h.narrow e (fun _ => op)) U f a m S.clock.totalDim
      (P.tariff t f v) := by
  obtain ⟨_, -, cut, k, ok⟩ := serve.fuel.issuer clear.valid.ordinary 0
  obtain ⟨_, az⟩ := clear.valid.ready v
  exact (serve.kiosk.tranche (W.held clear.toCove)).brill
    (clear.vested serve.fuel W.toBerth cut ok az 1 ha)

lemma quoin (clear : P.Clear D r K t f j v op)
    {P' : Pantry g} {K' v' op'} (clear' : P'.Clear D r K' t f j v' op')
    (serve : Ignition D r c h) (W : Watch h t f u d m e)
    (toll : ∀ z, (0 : ℝ) < z → P.L.toll v z ≤ P'.L.toll v' z)
    {x z} (live : XP.Live f (P.rate D K) x z) (live' : XP.Live f (P'.rate D K') x z) :
    XP.Quoin (h.narrow e (fun _ => op')) (h.narrow e (fun _ => op)) U f m x z z :=
  (serve.kiosk.tranche (W.held clear.toCove)).quoin
    (clear.ahead clear' serve.fuel W.toBerth toll live live')

variable [HaveLocale] {v₁ v₂ : S.FanMap}

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] [Serre.Available] in
/-- Pure fee splice over a partition. -/
lemma splice (G : P.Gate r K t f j)
    (part : Split l v₁ v₂ v) {q : Diadem g} (k : Crown q) (cut : Cutglass q)
    (key : P.L.Seal) (n : ℕ+) :
    Splice (P.site k v₁ key n) (P.site k v₂ key n) (P.site k v key n) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · have trade := G.valid.weave.trade q.A key n cut.usable k.epoch
    have coin (u : S.FanMap) : q.A.D.Coin (u.coin l) :=
      ⟨u.clopen_coin l,u.fixed_coin l⟩
    simp only [Pantry.site, ←part.union]
    exact coupon_join k G.valid.ordinary trade (coin _) (coin _) part.disj
  · funext x y
    have sum := v.mass_union l ((v.coin_union_iff l _ _).mp part.union.symm)
      ((v₁.coin_disjoint_iff l _).mp part.disj)
    simp only [Pantry.site, Pi.add_apply, sum, add_mul]

lemma cloven (clear : P.Clear D r K t f j v op)
    {op₁ op₂} (clear₁ : P.Clear D r K t f j v₁ op₁)
    (clear₂ : P.Clear D r K t f j v₂ op₂)
    (serve : Ignition D r c h) (W : Watch h t f u d m e)
    (part : Split l v₁ v₂ v)
    {a x z} (ha : a ∈ Set.Ioo 0 (P.rate D K)) (live : XP.Live f a x z) :
    XP.Cloven (h.narrow e (fun _ => op₁)) (h.narrow e (fun _ => op₂))
      (h.narrow e (fun _ => op)) U f m x z := by
  obtain ⟨_, -, cut, k, ok⟩ := serve.fuel.issuer clear.valid.ordinary 0
  obtain ⟨key, az⟩ := clear.valid.ready v
  have live' := live_up live ha.2.le
  exact (serve.kiosk.tranche (W.held clear.toCove)).cloven
    (clear₁.vested serve.fuel W.toBerth cut ok (az.sub part.sub₁) 1 ha)
    (clear₂.vested serve.fuel W.toBerth cut ok (az.sub part.sub₂) 1 ha)
    (clear.vested serve.fuel W.toBerth cut ok az 1 ha)
    (splice clear.toGate part k cut key 1)
    live
    (clear₁.ahead clear serve.fuel W.toBerth
      (fun _ _ => P.L.toll_sub part.sub₁ _) live' live')
    (clear₂.ahead clear serve.fuel W.toBerth
      (fun _ _ => P.L.toll_sub part.sub₂ _) live' live')

end Pantry.Clear
end OAI.NumberTheory.Langlands.LatticeModifications.Moray

