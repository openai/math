module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Gift
import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Gain
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shift

/-!
# Replaying

Edge prices on replaying a job in a new era.
Some cash lemmas in gain notation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open Mirror Filter Hum
open scoped Ac ENNReal

variable {I : Type} {U : UFrame I} {g : I → Gear} {M : Type*}

section
variable {J : Type} {V : UFrame J} (r : V.Reindex U)

abbrev dub {α : I → Sort*} (x : ∀ i, α i) : ∀ j, α (r j) :=
  fun j => x (r j)

abbrev replay {X : Wire g} (x : Sleeve X) : Sleeve (dub r X) :=
  ⟨dub r x.m, dub r x.cap, dub r x.base⟩

lemma dub_edge {X : Wire g} (m : I → ℝ) (a b : Cut X) :
    edge V (dub r m) (dub r a) (dub r b) = edge U m a b :=
  tendsto_nhds_unique (gain_tendsto ..) ((gain_tendsto ..).comp r.tendsto)

lemma replay_take {X : Wire g} (x : Sleeve X) (p : Cut X) :
    (replay r x).take V (dub r p) = x.take U p :=
  dub_edge ..

lemma replay_within {X : Wire g} (x : Sleeve X) (p : Cut X)
    (h : x.within U p) : (replay r x).within V (dub r p) :=
  (dub_edge ..).trans h

lemma replay_deficit {X : Wire g} (x : Sleeve X) (p : Cut X) :
    (replay r x).deficit V (dub r p) = x.deficit U p :=
  dub_edge r x.m x.cap (p ⊔ x.base)

variable {K : Type} [Fintype K] {X Y : K → Wire g} {Z : Wire g}
  {f : ∀ k, Pair (X k) (Y k) Z}
  {x : ∀ k, Sleeve (X k)} {y : ∀ k, Sleeve (Y k)} {z : Sleeve Z} {t e : ℝ≥0∞}

lemma of_replayCore (h : GiftCore V (fun k => dub r (f k))
    (fun k => replay r (x k)) (fun k => replay r (y k)) (replay r z) t e) :
    GiftCore U f x y z t e := by
  intro p q b hl hx hy ht
  have hb := h (fun k => dub r (p k)) (fun k => dub r (q k)) (dub r b)
    (fun k => r.tendsto.eventually (hl k)) (fun k => replay_within _ _ _ (hx k))
    (fun k => replay_within _ _ _ (hy k)) (fun k => (replay_deficit ..).trans_le (ht k))
  simp_rw [replay_take] at hb
  exact hb

lemma of_replay (h : Gift V (fun k => dub r (f k))
    (fun k => replay r (x k)) (fun k => replay r (y k)) (replay r z) t e) :
    Gift U f x y z t e :=
  fun D E hd he => of_replayCore r (h (dub r D) (dub r E) (fun _ => hd _) (fun _ => he _))

end

open Epic
open Custodian (Register)
variable {X : Wire g} {p : Register U g M X}
  {a b : M → ℝ} {A B : Cut X} {r t : ℝ}

lemma cash_gain {c : Pillar.Cash U} {w : I → ℝ} (h : c.pays w t) :
    gain U c.unit w = ENNReal.ofReal t :=
  tendsto_nhds_unique (gain_tendsto' c.pos w) (ENNReal.tendsto_ofReal h)

lemma cash_zero {c : Pillar.Cash U} (h : c.pays (fun i => gap (A i) (B i)) 0) :
    edge U c.unit A B = 0 :=
  (cash_gain h).trans ENNReal.ofReal_zero

lemma ambient_edge {D E : Cut p.amb} (h : p.crate.Below D E) :
    edge U p.money.unit D E = 0 :=
  cash_zero h

lemma obsolete (hf : p.Fiscal r) (ha : p.Full a A) (hb : p.Pays a B) :
    edge U p.money.unit B A = 0 :=
  cash_zero (hf.spans ha hb)

abbrev delay (t : ℝ) (A : Cut X) : Cut X :=
  fun i => (tau t _).pull (A i)

lemma delay_above (hf : p.Fiscal r) (hw : ∀ i, (p.crate.stall i).width = 1)
    (ha : p.Pays a A) (hb : p.Full b B) (hp : 0 ≤ a) (ht : 0 ≤ t)
    (hle : ∀ x, b x ≤ a x + t) :
    edge U p.money.unit A (delay t B) = 0 := by
  apply cash_zero
  apply hf.limit
  have paid := ((Crate.Pays.push ha hp ht).anti (show b ≤ _ from hle))
  have below := Crate.Full.spans hb _ paid
  rw [p.crate.adjoint] at below
  have eq : p.pre (delay t B) = p.crate.pull t (p.pre B) := by
    funext i
    let f := (g i).c.ev.map (p.send i)
    change f.pull ((tau t _).pull _) =
      (tau ((p.crate.stall i).width * t) _).pull (f.pull _)
    rw [hw, one_mul, ← Mor.seq_pull, ← Mor.seq_pull, tau_nat]
  rw [eq]
  exact below

/-- Two costs and a sleeve. -/
structure Loop (p : Register U g M X) (a b : M → ℝ) (t : ℝ) where
  le : a ≤ b
  step (x) : b x ≤ a x + t
  room : p.crate.Room a
  room' : p.crate.Room b
  cap : Cut X
  base : Cut X
  top : p.Full a cap
  bot : p.Full b base

namespace Loop
variable (x : Loop p a b t)

abbrev sleeve : Sleeve X := ⟨p.money.unit, x.cap, x.base⟩

lemma edge (hf : p.Fiscal r) :
    Hum.edge U p.money.unit x.cap x.base =
      ENNReal.ofReal (p.crate.value b - p.crate.value a) :=
  cash_gain (hf.gap_limit x.top x.bot x.room x.room' x.le)

include x in
lemma gain_nonneg (hf : p.Fiscal r) :
    0 ≤ p.crate.value b - p.crate.value a :=
  ge_of_tendsto (hf.gap_limit x.top x.bot x.room x.room' x.le)
    (p.money.pos.mono fun _ hi => div_nonneg (gap_nonneg ..) hi.le)

lemma back (hf : p.Fiscal r) : Hum.edge U p.money.unit x.base x.cap = 0 :=
  obsolete hf x.top (x.bot.pay.anti x.le)

end Loop

end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
