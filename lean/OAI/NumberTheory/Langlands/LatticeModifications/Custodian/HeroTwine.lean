module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Hero
public import OAI.NumberTheory.Langlands.Twine
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Hop
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal.Gap
import Mathlib.Tactic.Linarith

/-!
# Horizontal composition of earnings

Context strip prices have exact losses (currency scores). Thus
earnings compose, with no requirement for separate choices at the
many prices in a year. In particular this works for an arbitrarily
large **finite** number of steps in an episode.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian
open Filter Mirror Epic
open scoped Ac Topology
open Pillar (addC Cash Orchard)

variable {I : Type} {U : UFrame I} {g : I → Gear}
  {X Y Z : Wire g} {σ : Type}

section

variable {c d : Cash U} {x y z : I → ℝ}

private lemma sandwich (h : Par c d) (hx : c.pays x 0) (hy : d.pays y 0)
    (hz : ∀ᶠ i in U.f, 0 ≤ z i ∧ z i ≤ x i + y i) : c.pays z 0 := by
  have e : c.pays y 0 := hy.congr' (h.symm.mono fun i hi => by dsimp; rw [hi])
  have lim := Tendsto.add hx e
  rw [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [hz, c.pos] with _ hz hp using div_nonneg hz.1 hp.le
  · filter_upwards [hz, c.pos] with _ hz hp
    rw [←add_div]
    exact div_le_div_of_nonneg_right hz.2 hp.le

private lemma hop {a b n : I → ℝ} {r t : ℝ}
    (h : Par c d) (hx : c.min r x) (hy : d.min t y)
    (hn : d.pays n t) (ha : c.pays a 0) (hb : d.pays b 0)
    (hz : ∀ᶠ i in U.f, x i + y i - n i - a i - b i ≤ z i) : c.min r z := by
  intro ε hε
  let δ := ε / 5
  have hd : 0 < δ := by unfold δ; linarith
  filter_upwards [h, c.pos, hx δ hd, hy δ hd,
    hn.eventually (gt_mem_nhds (lt_add_of_pos_right _ hd)),
    ha.eventually (gt_mem_nhds (show 0 < δ from hd)),
    hb.eventually (gt_mem_nhds (show 0 < δ from hd)), hz] with i hi pos hx hy hn ha hb hz
  simp only [←hi] at hy hn ha hb
  have le := div_le_div_of_nonneg_right hz pos.le
  rw [sub_div, sub_div, sub_div, add_div] at le
  linarith only [hx, hy, hn, ha, hb, le, show δ = ε / 5 from rfl]

end

def twineMove (p : Pair X Y Z) (u : Move X) (v : Move Y) : Move Z :=
  fun i => Spigot.twine (p i) (u i) (v i)

namespace Register

/-- Width parity of two accounts. -/
def Similar {S : Type*} (p : Register U g S X) (q : Register U g S Y) :=
  (fun i => (p.acct i).stall.width) =ᶠ[U.f] fun i => (q.acct i).stall.width

lemma Similar.cut {S : Type*} {p : Register U g S X} {q : Register U g S Y}
    (h : p.Similar q) {a b} (hb : q.crate.Room b)
    (ha : 0 ≤ a) (le : a ≤ b) : p.crate.Room a := by
  obtain ⟨-, d, ⟨hd, pos⟩, l⟩ := hb
  refine ⟨ha, d, ⟨hd, ?_⟩, fun s => (le s).trans (l s)⟩
  filter_upwards [pos, h] with i hp he
  change (p.acct i).stall.width * d ≤ _
  rw [he]
  exact hp

variable {O : Orchard σ} {p : Register U g O.S X}
  {q : Register U g O.S Y} {r : Register U g O.S Z} {L : Shelves g}

lemma Deal.similar {d x y f} (h : p.Deal O q r L d x y f) :
    p.Similar r ∧ q.Similar r := by
  obtain ⟨_, h⟩ := h.blend
  exact ⟨h.blend.width.mono fun _ hi => hi.1, h.blend.width.mono fun _ hi => hi.2⟩

lemma Deal.profit [EpisodeKit] {d x y f}
    (h : p.Deal O q r L d x y f) (hw : Weather U O L) {b w}
    (hb : O.Live y b) (ha : q.Authorized O L y b w) :
    p.Profit O r x f b w where
  carry hv hr := (EpisodeKit.earns hw h).carry
    (h.similar.1.cut hr (hv.nonneg hw.debit) fun s =>
      le_add_of_nonneg_right (hb.valid.nonneg hw.debit s))
    (h.similar.2.cut hr (hb.valid.nonneg hw.debit) fun s =>
      le_add_of_nonneg_left (hv.nonneg hw.debit s))
    hr ha
  mono hv hp hr := (EpisodeKit.earns hw h).mono hv hb hp hr ha

variable {P Q R : Wire g}

lemma Profit.twine {x y} {u : Move P} {v : Move Q} {f : Pair X P Y} {l : Pair Y Q Z}
    {m : Pair P Q R} {k : Pair X R Z} {b c}
    (hu : p.Profit O q x f b u) (hv : q.Profit O r y l c v)
    (hw : Weather U O L) (hb : O.Valid b) (hc : O.Valid c)
    (hq : q.Promising O L y) (hp : Par p.money q.money) (hs : q.Similar r)
    (ru : ∀ᶠ i in U.f, (g i).c.rank (u i).carrier = 1)
    (rv : ∀ᶠ i in U.f, (g i).c.rank (v i).carrier = 1)
    (sq : ∀ᶠ i in U.f, f i ▷ₐ Q i ≫ₐ l i =
      (tAssoc ..).hom ≫ₐ X i ◁ₐ m i ≫ₐ k i) :
    p.Profit O r x k (b + c) (twineMove m u v) where
  carry {a E H} ha hr he hh := by
    have hab := ha.add hb
    rw [←add_assoc] at hr hh
    have rm := hs.cut hr (hab.nonneg hw.debit) (fun s =>
      le_add_of_nonneg_right (hc.nonneg hw.debit s))
    have full := Printable.full hq.printable rm
    refine sandwich hp (hu.carry ha rm he full) (hv.carry hab hr full hh) ?_
    filter_upwards [sq, ru, rv] with i sq ru rv
    constructor
    · unfold Earn Palet.fee
      rw [Palet.cost_nick]
      apply Palet.nick_nonneg
    · exact (g i).c.fee_twine_le _ _ _ _ _ _ _ _ _ sq ru rv
  mono {a h E H} ha pos hr he hh := by
    have hab := ha.add hb
    have hshift := hab.shift hw.sound pos.le
    rw [←add_assoc] at hr hh
    have eq : addC (a + b) h + c = addC (a + b + c) h := by
      ext
      exact add_right_comm _ _ _
    have cut : addC (a + b) h ≤ addC (a + b + c) h := by
      rw [←eq]; exact fun s => le_add_of_nonneg_right (hc.nonneg hw.debit s)
    have rm := hs.cut hr (hab.nonneg hw.debit) fun s =>
      (le_add_of_nonneg_right pos.le).trans (cut s)
    have rm' := hs.cut hr (hshift.nonneg hw.debit) cut
    have full := Printable.full hq.printable rm
    have full' := Printable.full hq.printable rm'
    refine hop hp (hu.mono ha pos rm' he full') (hv.mono hab pos hr full hh)
      (hq.fiscal.pay_strip hw.sound (hab.nonneg hw.debit) pos.le rm' full full')
      (hu.carry ha rm he full)
      (hv.carry hshift (eq ▸ hr) full' (eq ▸ hh)) ?_
    filter_upwards [sq, ru, rv] with i sq ru rv
    rw [gap_eq]
    exact (g i).c.fee_twine_hop _ _ _ _ _ _ _ _ _ sq ru rv _

end Register

namespace Wallet
variable {M : Books g} {O : Orchard σ} {p : Wallet U g O.S M}
  {x : Badges → σ → ℝ} {ok : Badges → Prop} {lag : Badges → Badges → Prop}
  {L : Shelves g} {d : ℝ → ℝ} {A B C : Badges}

lemma Trusted.hero [EpisodeKit] (h : p.Trusted O L d x ok lag)
    (hb : ok B) {b w} (hl : O.Live (x B) b) (ha : (p B).Authorized O L (x B) b w) :
    p.Hero O x ok lag B b w where
  eligible := hb
  valid := hl.valid
  rank := (h.securities hb).rank ha
  profit u v m l := (h.deal u hb v m l).profit h.weather hl ha

/-- Stability conditions for composing heroes. -/
structure Playground (U : UFrame I) (M : Books g)
    (ok : Badges → Prop) (lag : Badges → Badges → Prop) : Prop where
  ok_cat {A B C : Badges} : CatWords A B C → ok A → ok B → ok C
  lag_mono {A B A' B' : Badges} : ok A → ok B → ok A' → ok B' →
    A ⊆ A' → B' ⊆ B → lag B A → lag B' A'
  valid {A : Badges} : ok A → ∀ᶠ i in U.f, ∃ F, A ⊆ F ∧ (M i).Valid F

lemma Hero.twine (h : p.Trusted O L d x ok lag) (hp : Playground U M ok lag)
    {a b u v} (hu : p.Hero O x ok lag A a u) (hv : p.Hero O x ok lag B b v)
    (m : CatWords A B C) :
    p.Hero O x ok lag C (a + b) (twineMove (M.mul A B C) u v) := by
  have okc := hp.ok_cat m hu.eligible hv.eligible
  refine ⟨okc, hu.valid.add hv.valid, ?_, ?_⟩
  · filter_upwards [hu.rank, hv.rank] with i h₁ h₂
    exact ((g i).c.isRank.tensor _ _).trans ((congrArg₂ (·*·) h₁ h₂).trans (mul_one _))
  · intro D E hD hE n l
    obtain ⟨k, r⟩ := deg_three (A := D) (B := A) (C := B) (D := E)
      (by rw [add_assoc, m.add, n.add])
    have f := hp.ok_cat k hD hu.eligible
    have la := hp.lag_mono hD okc hD hu.eligible (fun _ t => t) m.left l
    have lb := hp.lag_mono hD okc f hv.eligible k.left m.right l
    refine (hu.profit hD f k la).twine (hv.profit f hE r lb) h.weather hu.valid hv.valid
      (h.promising f) (h.par hD hu.eligible f k la)
      (h.deal f hv.eligible hE r lb).similar.1 hu.rank hv.rank ?_
    filter_upwards [hp.valid hE] with _ hi
    obtain ⟨_, sub, valid⟩ := hi
    exact valid.assoc k r m n sub

end Wallet
end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
