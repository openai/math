module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Carry
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Adjust
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Securities

/-!
# Era earnings

Prove `EpisodeKit` criterion on the pair.

For the positive earnings, the payer can afford a slightly higher
fee: clearing means covering all full price plates there, as long as
the increase passes through a hot fee. Tune the new fee and a
slightly shorter slab so the product price still suffices and one
can use the warming condition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Mirror Epic
open scoped Ac
open Pillar (Orchard addC)

variable {I : Type} {U : UFrame I} {g : I → Gear} {X Y Z : Wire g}

namespace Register
section
variable {S : Type*} {p : Register U g S X} {a b : S → ℝ}

lemma room_mono (h : p.crate.Room b) (h₀ : 0 ≤ a) (le : a ≤ b) : p.crate.Room a := by
  obtain ⟨_, t, ht, up⟩ := h
  exact ⟨h₀, t, ht, fun i => (le i).trans (up i)⟩

lemma room_shift (ha : 0 ≤ a) {t : ℝ} (ht : 0 ≤ t)
    (h : p.crate.Room (addC a t)) : p.crate.Room a :=
  room_mono h ha (Orchard.le_addC _ ht)

lemma deep_slab [Nonempty S] (ha : 0 ≤ a) {t : ℝ} (ht : 0 ≤ t)
    (h : p.crate.Room (addC a t)) : p.crate.Deep t := by
  obtain ⟨_, b, hb, up⟩ := h
  have le : t ≤ b :=
    (le_add_of_nonneg_left (ha (Classical.ofNonempty))).trans (up _)
  refine ⟨ht, ?_⟩
  filter_upwards [hb.2] with i hi
  exact (mul_le_mul_of_nonneg_left le (p.crate.stall i).width_pos.le).trans hi

variable {q : Register U g S Y}

def width (p : Register U g S X) (i : I) := (p.crate.stall i).width

lemma deep_congr {t} (eq : p.width =ᶠ[U.f] q.width) (h : q.crate.Deep t) :
    p.crate.Deep t := by
  refine ⟨h.1, ?_⟩
  filter_upwards [eq, h.2] with i e hi
  change p.width i * t ≤ _
  exact e.symm ▸ (show q.width i * t ≤ _ from hi)

lemma room_congr (eq : p.width =ᶠ[U.f] q.width) (h : q.crate.Room a) :
    p.crate.Room a := by
  obtain ⟨ha,t,ht,up⟩ := h
  exact ⟨ha,t,deep_congr eq ht,up⟩
end

private lemma trim_profit_further {t w a b c : ℝ} (h : t < w) :
    ∃ e : ℝ, 0 < e ∧ t ≤ w - e * a * b * c := by
  have go : Filter.Tendsto (fun e => w - e * a * b * c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds w) := by
    have con : Continuous (fun e => w - e * a * b * c) := by fun_prop
    simpa using (con.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have pos : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < e := self_mem_nhdsWithin
  exact (pos.and (go.eventually (le_mem_nhds h))).exists

namespace Deal

variable {σ : Type} {O : Orchard σ} {L : Shelves g}
    {p : Register U g O.S X} {q : Register U g O.S Y} {r : Register U g O.S Z}
    {x y : σ → ℝ} {f : Pair X Y Z} {d : ℝ → ℝ}
    (deal : p.Deal O q r L d x y f)

include deal

lemma share_left : p.width =ᶠ[U.f] r.width :=
  deal.blend.choose_spec.blend.width.mono fun _ => And.left

lemma share_right : q.width =ᶠ[U.f] r.width :=
  deal.blend.choose_spec.blend.width.mono fun _ => And.right

variable {a b b₀ b' : O.Fee} {w : Move Y} {h : ℝ}
  {E : Plate g X} {H : Plate g Z}

/-- Earnings at a tuned payer fee and inner slab. -/
private lemma tuned [Nonempty O.S] (weather : Weather U O L)
    (ha : O.Valid a) (hb : O.Valid b) (hb' : O.Live y b')
    (le : b ≤ b₀) (le' : b₀ ≤ b') (hot : O.hot y b₀)
    {m} (margin : Margin O x y a b' m)
    (hh : 0 < h) (room : r.crate.Room (addC (a+b') h))
    (auth : q.Authorized O L y b w)
    (he : p.Full a E) (hf : r.Full (addC (a+b') h) H) :
    p.money.min (h * O.gross x) (Earn f w E H) := by
  have a0 := ha.nonneg weather.debit
  have b0 := hb'.valid.nonneg weather.debit
  have ra : p.crate.Room (addC a h) := room_congr deal.share_left <|
    room_mono room (fun i => add_nonneg (a0 i) hh.le)
      (Orchard.addC_mono (le_add_of_nonneg_right b0) le_rfl)

  have rb : q.crate.Room (addC b' h) := room_congr deal.share_right <|
    room_mono room (fun i => add_nonneg (b0 i) hh.le)
      (Orchard.addC_mono (le_add_of_nonneg_left a0) le_rfl)
  have dp := deep_slab a0 hh.le ra
  have rb' := room_shift b0 hh.le rb
  have rb₀ := room_mono rb' ((hb.nonneg weather.debit).trans le) le'
  obtain ⟨G, hg⟩ := deal.slow.fiscal.exists_full rb'
  obtain ⟨F, T, lease, cl⟩ := auth
  have light := Lease.light lease
  have paid := (hg.pay.wr light).anti le'
  have tiny := (deal.slow.fiscal.wr light).covers cl rb₀ hot le paid
  apply Budget.allMin
  intro t ht
  let u := max 1 (O.gross y)
  have hu : 0 < u := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  obtain ⟨e, pos, value⟩ := trim_profit_further (a := h) (b := u) (c := m ^ O.dim) ht
  have honors := deal.warm a b' m h ha hb' margin.1 margin.2.self_of_nhds.2
    hh dp ra rb room u e hu (le_max_right ..) pos
  refine Budget.lowerMin (honors E G H he hg hf F T w lease ?_) value
  exact Budget.raiseMax (Budget.toMax tiny)
    (mul_nonneg (mul_nonneg (deal.dimmer e pos).le hh.le) hu.le)


lemma mono (weather : Weather U O L) (ha : O.Valid a) (hb : O.Live y b)
    (hh : 0 < h) (room : r.crate.Room (addC (a+b) h))
    (auth : q.Authorized O L y b w)
    (he : p.Full a E) (hf : r.Full (addC (a+b) h) H) :
    p.money.min (h * O.gross x) (Earn f w E H) := by
  rcases isEmpty_or_nonempty O.S with empty|nel
  · have zero := weather.sound.pay_shift ha.mem x h
    rw [Subsingleton.elim (addC a h) a] at zero
    rw [show h * O.gross x = 0 by linarith]
    exact Budget.minNonneg (.of_forall fun _ => fee_nonneg ..)
  apply Budget.allMin
  intro t ht
  obtain ⟨u, m, b₀, b', hu, ht', le, le', smaller, hot, hb', margin⟩ :=
    adjust_slab x weather.sound ha hb hh ht
  have rb := room_mono room
    (((ha.add hb'.valid).shift weather.sound hu.le).nonneg weather.debit) smaller
  obtain ⟨J, hj⟩ := deal.prod.fiscal.exists_full rb
  have earned := deal.tuned weather ha hb.valid hb' le le' hot margin hu rb auth he hj
  have tiny := deal.par.pays (deal.prod.fiscal.spans hj (hf.pay.anti smaller))
  refine Budget.lowerMin (Budget.minTick earned tiny ?_) ht'.le
  obtain ⟨_, _, lease, _⟩ := auth
  filter_upwards [Lease.rank lease] with i rank using fee_loss_right rank _ _ _ _


lemma earns (weather : Weather U O L) : p.Earns O q r L x y f where
  carry := deal.carry
  mono := deal.mono weather
  earn {b w} hb room auth _ D par deep := by
    have dr := deep_congr deal.share_left.symm deep
    constructor
    · intro a z leap tx tz
      change O.Fee at a z
      have eq : z = a+b := sub_eq_iff_eq_add'.mp leap.2
      subst z
      have ra := room_tick weather.debit deep tx
      have rz := room_tick weather.debit dr tz
      exact par.pays (deal.carry ra room rz auth (deal.ctx.tag ra) (deal.prod.tag rz))
    · intro a z w leap hw pa pz
      change O.Fee at a z
      have eq : z = a+b := sub_eq_iff_eq_add'.mp leap.2
      subst z
      have live := Orchard.Road.paid pa
      have ra := room_tick weather.debit deep pa.tick
      have rz := room_tick weather.debit dr pz.tick'
      exact par.min (deal.mono weather live.valid hb hw rz auth
        (deal.ctx.tag ra) (deal.prod.tag rz))

end Deal
end Register

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
