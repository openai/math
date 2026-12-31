module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stock

/-!
# Candle capsules under relay

Pack once, meeting the row constraints for every row except on a small
set. The row-ready capsules have identical arrays with their main capsules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I J D ι : Type} {U : UFrame I} {B : I → Type}
variable {M : Machine J} {p : Lamps M}
variable {w : Woof J U B} {s : Station J} {r : Roles J}
variable {a : Forge M} {g : Guard M} {P : J → LoomPlan} {t : ℕ}

namespace Woof

def capsule (w : Woof J U B) (x : a.Box) (i : I) : (w.forge a i).Box :=
  fun b => x (w.toYear i b)

lemma loaded_of (i : I) (b : B i) (x : a.Box)
    (h : (w.forge a i).Loaded (w.station s i) (w.guard g i) (i := b) (w.capsule x i b)) :
    a.Loaded s g (x (w.toYear i b)) :=
  ⟨h.chip,h.disj,h.spark,h.anchor,h.anchor_disj,h.balance,h.aux⟩

lemma Holds.ready (hw : w.Holds s.U) {x : a.Box}
    (use : Usage s.U s.K s.F r x.foot)
    (row : ∀ᶠ i in U.f, (w.forge a i).Ready (w.station s i) (w.guard g i) (w.read r i)
      (w.capsule x i)) : a.Ready s g r x :=
  ⟨use, hw.tendsto (row.mono fun _ h => h.grows),
   hw.iff.mpr (row.mono fun i h => h.loaded.mono fun b => loaded_of i b x)⟩

private lemma slow_and {R Q} (h : Forge.Slow U R) (g : Forge.Slow U Q) :
    Forge.Slow U (fun k => R k ∧ Q k) := by
  obtain ⟨a,t,x⟩ := h
  obtain ⟨b,u,y⟩ := g
  refine ⟨a ⊓ b, tendsto_atTop.2 fun m => ?_, fun k v w =>
    ⟨x k v (w.mono fun _ h => h.trans inf_le_left),y k v (w.mono fun _ h => h.trans inf_le_right)⟩⟩
  filter_upwards [t.eventually (eventually_ge_atTop m),u.eventually (eventually_ge_atTop m)]
    with i p q using le_inf p q

lemma slow_pack (plan : LoomPlan.Sound P s r)
    (xs : s.F.supports a.x) (xp : 0 ≤ a.x) (st : a.Stocks s g) :
    Forge.Slow s.U (fun k => a.Ready s g r (a.pack P t s.F g k)) := by
  obtain ⟨m,tm,h⟩ := slow_and (st _ (a.footprint_reserve plan t))
    (Q := fun k => k ≤ᶠ[s.U.f] a.maxRef P) ⟨_, a.grows_max plan, fun _ _ => id⟩
  exact ⟨m,tm,fun k v w => a.ready_pack plan xs xp v (h k v w).2 (h k v w).1⟩

/-- Repeating plans: construct these just by hiring workers from a lane
growing at all levels. -/
structure Weaving (w : Woof J U B) (P : J → LoomPlan) (s : Station J)
    (r : Roles J) : Prop where
  holds : w.Holds s.U
  collects : w.Collects
  plan : LoomPlan.Sound P s r
  plans : ∀ᶠ i in U.f, LoomPlan.Sound (w.read P i) (w.station s i) (w.read r i)

variable [AddCommGroup D]

/--
Licensing data transferable to the main certification problem.
`pay` is an arbitrary extra payload on rows e.g. a row licensure at
different headings than the ones used for the candles here.
-/
structure Threaded (w : Woof J U B) (s : Station J) (g : Guard M)
    (d : Duplex p D) (h : Heading D ι) (θ : ℚ →+ Entry J D) (a : Forge M)
    (rowD : (i : I) → Duplex (w.lamp p i) D) (rowH : I → Heading D ι)
    (pay : ∀ i, (B i → Tokens) → (B i → ℕ) → Prop) : Prop where
  relays : w.Relays s θ d h rowD rowH
  axis : a.Axis s θ
  fixed : ∀ t, (θ t).year = fun _ => (θ t).width
  stocks : ∀ᶠ i in U.f, (w.forge a i).Stocks (w.station s i) (w.guard g i)
  candles : ∀ᶠ i in U.f,
    (w.forge a i).Candles (w.station s i) (rowD i) (rowH i) (w.ray θ i)
  extra : ∀ᶠ i in U.f, ∀ E, Forge.Reserve (w.station s i) E →
    Forge.Slow (w.inner i) (pay i E)

variable {d : Duplex p D} {h : Heading D ι} {θ : ℚ →+ Entry J D}
variable {rowD : (i : I) → Duplex (w.lamp p i) D} {rowH : I → Heading D ι}
variable {pay : ∀ i, (B i → Tokens) → (B i → ℕ) → Prop}

/-- Pack an axis at the prescribed worker reservation. -/
theorem Threaded.tie (z : w.Threaded s g d h θ a rowD rowH pay)
    (plan : w.Weaving P s r) (t : ℕ) :
    ∃ x : a.Box, x.foot = a.footprint P t s.F ∧
      a.Ready s g r x ∧ a.Candle s d h θ x.foot x.k ∧
      ∀ᶠ i in U.f, (w.forge a i).Ready (w.station s i) (w.guard g i) (w.read r i)
          (w.capsule x i) ∧
        pay i (w.capsule x i).foot (w.capsule x i).k := by
  let E := a.footprint P t s.F
  let Q (i) (k : B i → ℕ) :=
    (w.forge a i).Ready (w.station s i) (w.guard g i) (w.read r i)
      ((w.forge a i).pack (w.read P i) t s.F (w.guard g i) k) ∧
    (w.forge a i).Candle (w.station s i) (rowD i) (rowH i) (w.ray θ i)
      (w.read E i) k ∧ pay i (w.read E i) k

  have slow : ∀ᶠ i in U.f, Forge.Slow (w.inner i) (Q i) := by
    filter_upwards [plan.plans,z.stocks,z.candles,z.extra] with i p st ca ex
    have res := (w.forge a i).footprint_reserve p t
    exact slow_and (slow_pack p z.axis.supports z.axis.nonneg st) (slow_and (ca _ res) (ex _ res))
  obtain ⟨k, hk⟩ := plan.collects.slow slow
  let x := a.pack P t s.F g k
  refine ⟨x, rfl, plan.holds.ready (a.usage_footprint plan.plan t) ?_,
    z.relays.candle plan.holds ?_ ?_, ?_⟩
  · exact hk.mono fun _ hi => hi.2.1
  · exact fun q _ => Eventually.of_forall (fun i => congrFun (z.fixed q) i)
  · exact hk.mono fun _ hi => hi.2.2.1
  · exact hk.mono fun _ hi => ⟨hi.2.1, hi.2.2.2⟩

lemma weaving_hire {l : J → Lane} (hw : w.Holds s.U) (col : w.Collects)
    (row : ∀ᶠ i in U.f, Supply.Heading (w.inner i) (w.read s.K i) s.F (w.read l i))
    (roles : ManyRoles s.U r) :
    w.Weaving (fun j => LoomPlan.hireFrom (l j) (r j)) s r := by
  refine ⟨hw,col,LoomPlan.hireFrom_sound ?_ ?_ roles Pocket.zero,?_⟩
  · exact hw.tendsto (row.mono fun _ hi => hi.1)
  · exact hw.iff.mpr (row.mono fun _ hi => hi.2.mono fun _ hb => hb.has)
  · obtain ⟨k,hk⟩ := roles
    filter_upwards [row,hw.iff.mp hk] with i hi g
    exact LoomPlan.hireFrom_sound hi.1 (hi.2.mono fun _ hb => hb.has) ⟨k,g⟩ Pocket.zero

end Woof
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
