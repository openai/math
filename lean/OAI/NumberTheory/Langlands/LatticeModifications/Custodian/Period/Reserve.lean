module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Award
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Payment

/-! # Reserve from period bank -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

open Filter PIT Supply Teller
open scoped Ac
open Pillar (Orchard Annual Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}
  {s : Station I} {h : Holders p} {O : Orchard σ}
  {q : Period s h O}

lemma Good.turn (g : q.Good) (k : Knobs I) : (q.turn k).Good :=
  { g with printing := {g.printing with}, imprint := {g.imprint with} }

lemma Bank.turn (g : q.Bank) (k : Knobs I) : (q.turn k).Bank where
  toGood := g.toGood.turn k
  slots := g.slots
  binding := g.binding

variable {x : Qty} {Y : I → Tokens}

lemma page_stack [PrintingKit] (h : s.F.White x) (g : Stack s x Y) :
    PlainPage s Y := by
  let t : Station I := { s with trim := fun _ => True, starts := fun _ => Tokens.Steps }
  have st : Steps t x Y :=
    ⟨g.reserve.toAllowed, g.steps.mono (fun _ j => ⟨j.plain, j⟩), trivial, g.width⟩
  have p := PrintingKit.steps (s := t) h st
  exact { p with }

lemma white_scale {f : Face} (g : f.White x) {t : ℚ} (pos : 0 < t) :
    f.White (t • x) where
  supports c hc := by rw [Pi.smul_apply, g.supports c hc, smul_zero]
  nonneg c := mul_nonneg pos.le (g.nonneg c)
  positive j hj := by
    obtain ⟨k, p⟩ := g.positive j hj
    exact ⟨k, mul_pos pos p⟩

variable {D : Type} [AddCommGroup D] [Module ℚ D]
  {fee : D →+ O.Fee} {r : Reel M D} {a : D}

lemma live_scale (so : O.Sound) (l : O.Live (q.annual.ink x) (fee a)) {t : ℚ} (pos : 0 < t) :
    O.Live (q.annual.ink (t • x)) (fee (t • a)) := by
  change O.Live (q.paint (s.here (t • x))) _
  rw [map_rat_smul, map_rat_smul, map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ,
    ← Rat.cast_smul_eq_qsmul ℝ]
  exact l.smul so (by positivity)

lemma Good.finances (g : q.Good) (v : O.Valid (fee a)) : q.Finances fee (q.reel fee) x a := by
  have e : tickets (q.reel fee) x a = q.receipt (fee a) := by
    funext n
    change q.buy (fee _) = q.buy _
    rw [map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast]
  unfold Finances
  rw [e]
  exact g.insured v

variable [PrintingKit] [EpisodeKit] [RaiseKit] [PeriodKit]

lemma Bank.wins (g : q.Bank) (w : s.F.White x) (l : O.Live (q.annual.ink x) (fee a))
    (f : q.Finances fee r x a) (stk : Stack s x Y) (v : Button M Y)
    (wh : ∀ᶠ i in s.U.f, r.Wheel x a i (Y i) (v i)) :
    (q.award fee).wins x a v := by
  have ps := page_stack w stk
  have claim : Lodged s x (tickets r x a) Y v := by
    filter_upwards [wh] with i h
    obtain ⟨n, h⟩ := h
    exact ⟨n, h.mono fun _ _ h => ⟨h.1, h.2.1, h.2.2.2⟩⟩
  refine ⟨fun k => ?_, fun _ => { stk with }, g.writ ps claim w f⟩
  have pt : PlainPage (k.turn s) Y := { ps with }
  exact (g.turn k).bonded.paid w l pt (m := tickets r x a) f claim

lemma Bank.reliable (g : q.Bank) (w : s.F.White x) (l : O.Live (q.annual.ink x) (fee a))
    (f : ∀ t : ℚ, 0 < t → q.Finances fee r (t • x) (t • a)) :
    r.Reliable (q.award fee) s x a :=
  fun t p _ => g.wins (white_scale w p) (live_scale g.sound l p) (f t p)

theorem Bank.reserve (g : q.Bank) : q.Reserve fee where
  bonded k := (g.turn k).bonded
  finances := g.toGood.finances
  wins w l f := g.wins w l f
  reliable := g.reliable
  native w l := g.reliable w l fun _ p => g.toGood.finances (live_scale g.sound l p).valid

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
