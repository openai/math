module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Ballad
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Delivery

/-!
# Settled postings of a ballad

Marks and weights through every positive aperture. Pairing of the
songs produces compatible invoices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open Mirror Filter Hum
open scoped Ac ENNReal

namespace Ballad

open CategoryTheory.Langlands

variable [Serre.Available.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J} {g : J × I → Gear}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {k : ∀ t, Tone.Clef (g t) (C t.2)} {P : Depot J} {v : Viewport U} {d : ℕ}
local notation "R" => V.prod U
local notation "w" => v.outer V

section
variable {h u : ℝ} (x : Ballad k P V v d h u) {p q L : ℝ}

include x in
lemma height : 0 < h := x.hears.1

lemma u_flags : x.flags.u = u :=
  (x.window.u x.watt).trans x.density

abbrev target := x.radio.target

lemma settlement :
    Settlement x.rectangles (x.watt.record _) x.flags x.table x.hi h :=
  x.welcome.settle _ x.hears

def invoice (L : ℝ) : Invoice x.flags (x.target.shutter w) L :=
  x.settlement.invoice L x.lower_le

def mark (p : ℝ) : x.target.Pic w :=
  x.table.deposit V x.flags p (h+x.table.cash) ⊔ x.floor

lemma floor_mark (p) : x.floor ≤ x.mark p := le_sup_right

lemma post (hp : p ≤ L) :
    (x.invoice L).post (x.flags.cup L h p) = x.mark p :=
  Invoice.post_cup _ x.height.le hp

lemma mark_high (p) : x.mark p ≤ x.high :=
  sup_le (x.settlement.pay p) x.floor_le

lemma mark_eq (hp : x.radius ≤ p) : x.mark p = x.high :=
  le_antisymm (x.mark_high _) ((x.settlement.recover x.detects hp).trans
    (sup_le (sup_le le_sup_left (x.lower_le.trans le_sup_right)) le_sup_right))

def plain (p : ℝ) : (x.A.outer V).Pic w :=
  x.table.deposit V x.window.plain p (h+x.table.cash) ⊔ x.dust.cover

lemma mark_plain (p : ℝ) : x.mark p = x.watt.record w (x.plain p) := by
  rw [plain, Aerial.Watt.record_sup, ← x.welcome.natural]; rfl

def weight (p : ℝ) := gap (x.plain p) x.dust.cover

lemma gap_mark (p) : gap (x.mark p) x.floor = x.weight p := by
  rw [mark_plain]
  exact Aerial.Watt.gap_record ..

lemma weight_eq (hp : x.radius ≤ p) : x.weight p = x.cost := by
  rw [← gap_mark, mark_eq _ hp]
  exact x.cost_eq.symm

lemma mark_mono (hp : p ≤ q) : x.mark p ≤ x.mark q := by
  rw [← x.post hp, ← x.post (le_refl q)]
  exact Invoice.post_mono _ x.height.le (x.flags.mono (min_le_min hp le_rfl) _)

lemma cup_gap (hp : 0 < p) (hl : p ≤ L) :
    gap (x.flags.cup L h p) ⊥ = h * (u * vol d p) := by
  rw [rankIcc_gap]
  change gap (x.flags.cut (min p L) h) ⊥ = _
  rw [min_eq_left hl, Snapshot.gap_bot, Shaft.length _ x.height.le, x.flags.rate hp, x.u_flags]
  rfl

lemma weight_le (hp : 0 < p) : x.weight p ≤ h * (u * vol d p) := by
  rw [← gap_mark, ← x.post (le_refl p),
      show x.floor = (x.invoice p).post (⊥ : x.flags.Tray p h) from
        ((x.invoice p).post_bot x.height.le).symm, ← x.cup_gap hp le_rfl]
  exact Invoice.gap_post_le _ x.height.le ..

lemma cost_le (hp : 0 < p) (hr : x.radius ≤ p) : x.cost ≤ h * (u * vol d p) :=
  (x.weight_eq hr).symm.trans_le (x.weight_le hp)

lemma deficit_mono (hp : 0 < p) (hl : p ≤ q) :
    h * (u * vol d p) - x.weight p ≤ h * (u * vol d q) - x.weight q := by
  have e {α} [Lattice α] [Ranked α] {a b c : α} (ab : a ≤ b) (bc : b ≤ c) :
      gap c a - gap b a = gap c b := by
    simp only [gap, inf_eq_right.mpr ab, inf_eq_right.mpr bc, inf_eq_right.mpr (ab.trans bc)]
    ring
  rw [← gap_mark, ← gap_mark, ← x.cup_gap hp hl, ← x.cup_gap (hp.trans_le hl) le_rfl]
  have le : x.flags.cup q h p ≤ x.flags.cup q h q :=
    x.flags.mono (min_le_min hl le_rfl) _
  have d' : gap (x.mark q) x.floor - gap (x.mark p) x.floor ≤
      gap (x.flags.cup q h q) ⊥ - gap (x.flags.cup q h p) ⊥ := by
    rw [e (x.floor_mark p) (x.mark_mono hl), e bot_le le,
      ← x.post hl, ← x.post le_rfl]
    exact Invoice.gap_post_le _ x.height.le ..
  linarith

/-- Wearing a mark through the indicated aperture. -/
def Wears (p : ℝ) (K : Cut x.X) :=
  (x.mark p).val ≤ x.radio.signal K

lemma wears_base (p) : x.Wears p x.s.base := by
  rw [Wears, x.base]
  exact x.mark_high _

lemma wears_bot (p) : x.Wears p ⊥ :=
  (x.wears_base p).trans (x.radio.signal_le _)

lemma wears_power {D : Wire g} {K : Cut x.X} (hw : x.Wears p K) (hd : Light D) :
    (x.power hd).Wears p (carry K D) := by
  rw [Wears, mark_plain, Aerial.Watt.record_val] at *
  change (x.radio.power _ hd).watt.play w (x.plain p).val ≤
    (x.radio.power _ hd).signal (carry K D)
  rw [x.radio.play_power, x.radio.signal_power]
  exact ((x.radio.extra hd).play_le w ..).mpr hw

/-- Rebasing a sleeve for parameter roles. -/
abbrev loan (K : Cut x.X) : Sleeve x.X := ⟨x.s.m, x.s.cap, K⟩

end

section
variable (o : Order d) (x : Ballad k P V v d o.h o.u)

@[instance_reducible]
def bill (K : Cut x.X) : Bill R o (x.loan K) where
  cat := _
  wire := _
  pack := _
  v := x.voice
  a := _
  b := _
  jet := x.flags
  density := x.u_flags
  invoice := x.invoice o.L

lemma paid (K : Cut x.X) {p : ℝ} (hp : p ≤ o.L) :
    (x.bill o K).paid p = x.mark p :=
  x.post hp

omit [Serre.Available] in
private lemma room : o.C ≤ o.L :=
  (le_add_of_nonneg_right o.b_pos.le).trans o.room

lemma crown {K : Cut x.X} (hw : x.Wears o.b K) {θ : ℝ}
    (full : o.h * (o.u * vol d o.b) - x.weight o.b + θ ≤ o.thresh) :
    (x.bill o K).Crown θ where
  cap := x.cap
  low := Or.inr (by rw [x.paid o _ (o.b_le.trans (room o))]; exact hw)
  full := by
    rw [x.paid o _ (o.b_le.trans (room o))]
    rw [← x.gap_mark] at full
    exact full

abbrev sale : Bill R o x.s := x.bill o x.s.base

lemma found (h : x.radius ≤ o.C) : (x.sale o).Detects 0 where
  cap := x.cap.ge
  cover := by
    rw [sale, paid _ _ _ (room o), x.mark_eq h]
    change (elen _).eGap (x.radio.signal x.s.base) _ ≤ _
    rw [x.base]
    exact ((elen_faithful _).eGap_eq_zero.mpr le_rfl).le

lemma charges : (x.sale o).Charges := by
  rw [Bill.Charges, sale, x.paid o _ (room o)]
  exact x.wears_base _

variable {x} {y z : Ballad k P V v d o.h o.u} {f : Pair x.X y.X z.X}

@[instance_reducible]
def Duet.pairing (p : Duet x y z f) (A B C) :
    Bill.Pairing f (x.bill o A) (y.bill o B) (z.bill o C) where
  fieldSplit := p.split
  depot := (P.outer I).split w p.sends
  sends := p.voice_sends
  floors := p.sees
  jets := p.pair x.watt y.watt z.watt p.feed
  together := {
    cash := p.adds.1
    compat := (P.outer I).compat w p.sends (x := x.table.outer I)
      (y := y.table.outer I) (z := z.table.outer I)
      ⟨p.adds.1, fun _ _ => p.adds.2 ..⟩
  }

end

end Ballad
end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
