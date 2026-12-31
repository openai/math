module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Palette
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar.PriceYear
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Ember
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar.Bidding

/-!
# Live prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac Topology
open Pillar (Orchard Annual Cash addC Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}

namespace Period
variable {s : Station I} {h : Holders p} {O : Orchard σ} {q : Period s h O}
variable {A B C : I → Tokens} {x : Qty} {m : I → Marker}

namespace Palette
variable (P : Palette q)
include P

lemma heat (j : q.Joint A B C) (l : Steady s A) (r : Steady s B)
    {a} (ha : O.Valid a) :
    q.calendar.Flame 0 A 0 B C a := by
  intro b hb cu w hw ε hε
  obtain ⟨m, hm, hi⟩ := cu
  obtain ⟨u, hu⟩ := exists_gt (max 0 (O.gross (q.z B)))
  obtain ⟨hu, k⟩ := max_lt_iff.mp hu
  have lim : Tendsto (fun t => w * O.gross (P.swatch A t) / 1) s.U.f
      (𝓝 (w * O.gross (q.z A))) := by simpa using (P.gross l).const_mul w
  obtain ⟨e, he, hot⟩ := Ember.heat (area := fun _ => 1) (.of_forall fun _ => one_pos)
    lim w u (m^O.dim) hε
  obtain ⟨_, t⟩ := P.trusts.exists
  refine ⟨P.d e * w * u, mul_pos (mul_pos (t.dimmer _ he) hw) hu, ?_⟩
  filter_upwards [P.deal j, hot, (P.gross r).eventually (ge_mem_nhds k),
    P.room j.left (ha.shift P.loose.sound hw.le),
    P.room j.right (hb.valid.shift P.loose.sound hw.le),
    P.room j.product ((ha.add hb.valid).shift P.loose.sound hw.le),
    P.deep j.left hw.le, ((P.color l).prodMk_nhds (P.color r)).eventually hi]
    with t deal ht bt l r c deep hi
  have area : q.calendar.area t = 1 := rfl
  rw [area, mul_one]
  rw [mul_one u] at ht
  exact (deal.warm a b m w ha ⟨deal.slow.wide, hb.valid, hi.1⟩ hm hi.2 hw deep l r c
    u e hu bt he).weaken ht

private abbrev V (q : Period s h O) (A : I → Tokens) (a : O.Fee) (t : I) :=
  (q.till A t).crate.value a

variable {a b : O.Fee}

private lemma value_mono (g : PlainPage s A) (ha : O.Valid a) (hb : O.Valid b)
    (le : a ≤ b) :
    ∀ᶠ t in s.U.f, V q A a t ≤ V q A b t := by
  filter_upwards [P.promise g, P.room g ha, P.room g hb] with t p r u
  refine sub_nonneg.mp (ge_of_tendsto
    (p.fiscal.gap_limit (p.tag r) (p.tag u) r u le) ?_)
  filter_upwards [(q.till A t).money.pos] with i hi
  exact div_nonneg (gap_nonneg ..) hi.le

private lemma value_hot (g : Steady s A) (ha : O.Valid a) (h : O.hot (q.z A) a) :
    Tendsto (V q A a) s.U.f (𝓝 (O.pay (q.z A) a)) := by
  apply Tendsto.congr' _
    (((P.loose.sound.pay_continuous ha.mem).tendsto _).comp (P.color g))
  filter_upwards [P.promise g.toPlainPage, P.room g.toPlainPage ha,
    (P.color g).eventually (P.loose.sound.hot_nhds h)] with t p r h
  exact (p.pay r (P.loose.sound.hot_weak h)).symm

private lemma value_limit (g : Steady s A) (ha : O.Live (q.z A) a) :
    Tendsto (V q A a) s.U.f (𝓝 (O.pay (q.z A) a)) := by
  apply tendsto_order.2
  have below := P.loose.sound.bounded ha.mem
  constructor
  · intro r h
    obtain ⟨ε, hp, lt⟩ : ∃ ε : ℝ, 0 < ε ∧
        r < O.pay (q.z A) a - ε - ε * O.gross (q.z A) := by
      have cont : Continuous (fun ε => O.pay (q.z A) a - ε - ε * O.gross (q.z A)) :=
        (continuous_const.sub continuous_id).sub (continuous_id.mul continuous_const)
      have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
      exact (pos.and (lim.eventually (eventually_gt_nhds (by simpa using h)))).exists
    obtain ⟨b, hb, _, hot, _, le, close⟩ := ha.to_hot P.loose.sound below hp
    have t := (P.value_hot g hb.valid hot).sub (P.charge g ha.valid hp.le)
    have k : r < O.pay (q.z A) b - ε * O.gross (q.z A) := by
      exact lt.trans (sub_lt_sub_right (by linarith only [(abs_lt.mp close).1]) _)
    filter_upwards [t.eventually (eventually_gt_nhds k),
      P.value_mono g.toPlainPage hb.valid (ha.shift P.loose.sound hp.le).valid le]
      with t lt vb
    change r < V q A b t - (V q A (addC a ε) t - V q A a t) / 1 at lt
    linarith only [lt, vb]
  · intro r h
    obtain ⟨b, hb, _, hot, le, _, close⟩ :=
      ha.to_hot P.loose.sound below (sub_pos.mpr h)
    have k : O.pay (q.z A) b < r := by linarith only [(abs_lt.mp close).2]
    filter_upwards [(P.value_hot g hb.valid hot).eventually (eventually_lt_nhds k),
      P.value_mono g.toPlainPage ha.valid hb.valid le]
      with t lt va
    exact va.trans_lt lt

lemma live (g : Steady s A) (ha : O.Live (q.z A) a) :
    Tendsto (fun t => (q.till A t).crate.value a) s.U.f (𝓝 (O.pay (q.z A) a)) :=
  P.value_limit g ha

lemma ceiling (g : Steady s A) :
    ∃ C, ∀ᶠ t in s.U.f, ∃ r ≤ C, (q.till A t).Fiscal r := by
  obtain ⟨C, gt⟩ := exists_gt (O.gross (q.z A))
  refine ⟨C, ?_⟩
  filter_upwards [P.promise g.toPlainPage, (P.gross g).eventually (ge_mem_nhds gt)] with t p le
  exact ⟨_, le, p.fiscal⟩

omit P in
private lemma size_sync {g : Mirror.Gear} {X X' : g.N} {U : g.c.Cut X} {V : g.c.Cut X'}
    (e : Sync g.c.Cut U V) : gap ⊤ V = gap ⊤ U := by cases e; rfl

lemma cost (g : Steady s A) (ha : O.Live (q.z A) a) :
    (q.coin A).pays (fun i => gap ⊤ ((q.panel a).on A i)) (O.pay (q.z A) a) := by
  have bid := P.bid g.toPlainPage
  apply bid.pays_limit (f := V q A a) P.setup
  · simpa [calendar] using P.value_limit g ha
  filter_upwards [bid.readout ha.valid] with t h
  obtain ⟨e⟩ := h
  apply (e.fiscal.value e.full e.room).congr'
  filter_upwards [e.sync] with i r
  exact congrArg (· / _) (size_sync (g := q.calendar.gears t i) r)

lemma display (g : q.annual.Post 0 A m) (ha : O.Valid a) :
    h.Shows s.U ((q.panel a).on A) (q.annual.shelf 0 A a) :=
  (P.bid (post_steady g).toPlainPage).display P.setup ha

lemma pay_gap (g : q.annual.Post 0 A m) (ha : O.Live (q.z A) a) :
    (q.annual.cash m).pays (fun i => gap ⊤ (q.annual.shelf 0 A a i)) (O.pay (q.z A) a) :=
  ((P.pledged g).pair P.setup (Holders.shows_top P.setup.valid)
    (P.display g ha.valid)).pays (P.cost (post_steady g) ha)

lemma even (g : q.annual.Post 0 A m) (ha : O.Valid a) {w} (hw : 0 < w) :
    (q.annual.cash m).pays (fun i =>
      @Pillar.drop (q.annual.shop i) _ (q.annual.shelf 0 A a i)
        (q.annual.shelf 0 A (addC a w) i)) (w * O.gross (q.z A)) := by
  have z := post_steady g
  have h' := ha.shift P.loose.sound hw.le
  apply (P.pledged g).bridge P.setup (P.display g ha) (P.display g h')
  have d := P.bid z.toPlainPage
  exact d.pays_limit P.setup (P.charge z ha hw.le)
    (d.reads_delta ha h' (fun _ => le_add_of_nonneg_right hw.le))

end Palette
end Period

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
