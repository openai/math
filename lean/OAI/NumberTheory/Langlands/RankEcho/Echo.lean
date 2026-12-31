module

public import Mathlib.Order.Filter.CountableInter
public import OAI.NumberTheory.Langlands.RankedBasic
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Interpreting cuts residually

An eventual-exact (not merely convergent) form of rank lattice
realization useful with Baire specialization, i.e. a countably complete
filter interpreted as "almost everywhere". Each cut is realized by an
assignment at all test points. These need not obey uniform conditions
at *any* one point. Identities transfer in arbitrary countable patterns,
including limit operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter Topology

variable {I : Type*}

/-- A realization of the rank lattice `L` in `M`, correct along `l` for
each operation individually. -/
structure RankEcho (l : Filter I) (L M : Type*)
    [Lattice L] [BoundedOrder L] [Ranked L] [Lattice M] [BoundedOrder M] [Ranked M] where
  rep : L → I → M
  bot : ∀ᶠ i in l, rep ⊥ i = ⊥
  top : ∀ᶠ i in l, rep ⊤ i = ⊤
  inf (x y : L) : ∀ᶠ i in l, rep (x ⊓ y) i = rep x i ⊓ rep y i
  sup (x y : L) : ∀ᶠ i in l, rep (x ⊔ y) i = rep x i ⊔ rep y i
  rank (x : L) : ∀ᶠ i in l, rk (rep x i) = rk x

namespace RankEcho
variable {L M : Type*} {l : Filter I}

section
variable [Lattice L] [BoundedOrder L] [Ranked L] [Lattice M] [BoundedOrder M] [Ranked M]
variable (e : RankEcho l L M) (x y : L)

lemma gap : ∀ᶠ i in l, gap (e.rep x i) (e.rep y i) = gap x y := by
  filter_upwards [e.inf x y, e.rank (x ⊓ y), e.rank x] with i h r s
  rw [Langlands.gap, ← h, r, s, Langlands.gap]

lemma rdist : ∀ᶠ i in l, rdist (e.rep x i) (e.rep y i) = rdist x y := by
  filter_upwards [e.gap x y, e.gap y x] with i h k
  rw [Langlands.rdist, h, k, Langlands.rdist]

lemma le_iff : ∀ᶠ i in l, e.rep x i ≤ e.rep y i ↔ x ≤ y := by
  filter_upwards [e.gap x y] with i h
  rw [← gap_eq_zero, h, gap_eq_zero]

lemma finset_sup {J : Type*} (s : Finset J) (x : J → L) :
    ∀ᶠ i in l, e.rep (s.sup x) i = s.sup fun j => e.rep (x j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using e.bot
  | @insert j s _ ih =>
    simp only [Finset.sup_insert]
    filter_upwards [ih, e.sup (x j) (s.sup x)] with i h k
    rw [k,h]

lemma tendsto [MetricSpace L] [MetricSpace M] [RankMetric L] [RankMetric M]
    [CountableInterFilter l] {J : Type*} [Countable J] {f : J → L} {m : Filter J}
    (h : Tendsto f m (𝓝 x)) :
    ∀ᶠ i in l, Tendsto (fun j => e.rep (f j) i) m (𝓝 (e.rep x i)) := by
  filter_upwards [eventually_countable_forall.mpr (fun j => e.rdist (f j) x)] with i hi
  rw [tendsto_iff_dist_tendsto_zero] at *
  refine h.congr (fun j => ?_)
  simpa only [dist_eq_rdist] using (hi j).symm

end

variable [CompleteLattice L] [Ranked L] [CompleteLattice M] [Ranked M]
variable [RankCC L] [RankCC M] [CountableInterFilter l] (e : RankEcho l L M)

open scoped RankMetric in
private theorem approx [MetricSpace L] [RankMetric L] {J : Type*} (f : J → L) :
    Tendsto (fun s : Finset J => s.sup f) atTop (𝓝 (⨆ j, f j)) := by
  have h : (⨆ j, f j) = ⨆ s : Finset J, s.sup f :=
    le_antisymm (iSup_le (fun j => le_iSup_of_le {j} (by simp)))
      (iSup_le (fun _ => Finset.sup_le (fun j _ => le_iSup f j)))
  rw [h]
  exact tendsto_atTop_iSup (fun _ _ => Finset.sup_mono)

theorem iSup {J : Type*} [Countable J] (x : J → L) :
    ∀ᶠ i in l, e.rep (⨆ j, x j) i = ⨆ j, e.rep (x j) i := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace M
  filter_upwards [e.tendsto _ (approx x),
    eventually_countable_forall.mpr (fun s => e.finset_sup s x)] with i h eq
  exact tendsto_nhds_unique (h.congr eq) (approx _)

theorem iInf {J : Type*} [Countable J] (x : J → L) :
    ∀ᶠ i in l, e.rep (⨅ j, x j) i = ⨅ j, e.rep (x j) i := by
  let e' : RankEcho l Lᵒᵈ Mᵒᵈ :=
    { rep := fun x i => OrderDual.toDual (e.rep x.ofDual i)
      bot := e.top
      top := e.bot
      sup := e.inf
      inf := e.sup
      rank := by
        intro x
        filter_upwards [e.rank x.ofDual, e.rank ⊥, e.rank ⊤, e.bot, e.top]
          with i hx hb ht eb et
        change _ = rk (OrderDual.toDual x.ofDual)
        rw [rk_toDual, rk_toDual, hx, Ranked.dualOffset_eq, Ranked.dualOffset_eq]
        rw [← hb, ← ht, eb, et] }
  exact e'.iSup (fun j => OrderDual.toDual (x j))

end RankEcho
end OAI.NumberTheory.Langlands
