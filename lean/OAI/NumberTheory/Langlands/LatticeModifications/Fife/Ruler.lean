module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Stay
public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Relative
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Pressing

/-!
# Exact denominator on unary tiers after a schedule shift
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fife
open Supply PIT KH Emission Filter Lander

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I} {d : Deck U}
  {T : Theme I} {P : T.Patch} {m : T.Records}
  {t : Terrain l y} {s : Schedule S.clock} {f g : Face}

variable {j : ℕ} {r : S.Leg → ℝ} {q : Fuel}

private lemma scale (q : Fuel) (tray : Tray)
    (shift : ∀ c ∈ g, t.sched.relative c - s.relative c = S.clock.shift r 0)
    {n : Marker} (slots : n.slots = {j}) (on : (n.badge j).col ∈ g) :
    (q.rates s tray).scale.unit n =
      S.clock.vol r * (q.rates t.sched tray).scale.unit n := by
  simp only [Scale.unit, Marker.word, slots, Finset.image_singleton, Finset.prod_singleton]
  have e : s.ratio (n.badge j) = S.clock.vol r * t.sched.ratio (n.badge j) := by
    apply (div_eq_iff (t.sched.ratio_pos _).ne').mp
    rw [Schedule.ratio_compare, shift _ on, ClockData.onsetProd_shift,
      ClockData.onsetProd_zero, one_div, inv_inv]
  change q.swift _ * s.ratio (n.badge j) =
    _ * (q.swift _ * t.sched.ratio (n.badge j))
  rw [e, mul_left_comm]


lemma unit [SprintKit]
    (fuel : P.Fueled U q (fun _ => s)) (dim : q.d = S.clock.totalDim) (pos : 0 < q.d)
    (fit : Terrain.Fits f t)
    (shift : ∀ c ∈ g, t.sched.relative c - s.relative c = S.clock.shift r 0)
    (under : d.Under f) (ok : P.OK d m) (unary : g.slots = {j})
    {x A n b} (a : Tier d g b x A n) :
    ∀ᶠ i in U.f, (m.station U g).unit n i / q.ribbon (glyph d A i) =
      S.clock.vol r * t.unit q.gears (glyph d A i) := by
  have align := (Deposited.of_season pos ((fit.const U).seasonIn d.epoch) under).aligned
  filter_upwards [card_match_unit fuel ok,align,a.allowed.valid,a.plain,
    a.marked,a.load.receipts under.valid] with i en aligned sub pl marked fee
  have badges := pl.badges (under.valid.tray_names i) sub
  apply (div_eq_iff (q.ribbon_pos _).ne').mpr
  refine (en _ (marked.1.subset.trans sub)).trans ?_
  have slots := marked.2.trans unary
  have col := fee.on.col (Tokens.pay_mono marked.1.subset
    (Marker.badge_mem (slots.symm ▸ Finset.mem_singleton_self j)))
  refine (scale q _ shift slots col).trans ?_
  rw [fee.cash,Terrain.unit_withZoom,mul_assoc,mul_comm _ (q.ribbon _)]
  congr 1
  rw [← aligned.sorted.marked marked.1 badges ((fee.slots a.white).trans marked.2.symm)]
  exact aligned.unit dim badges

end OAI.NumberTheory.Langlands.LatticeModifications.Fife
