module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Tick
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Uniform bounds for hourglass tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Build

open Supply PIT Filter

set_option autoImplicit false

variable {I : Type} {M : Machine I}
  {l : Hardware I} {s : Station I}
  {Y : I → Tokens} {β : I → Badge} {z : Stamp M}

/-- Facts about individual term words of an applicable packet, to use at one year. -/
structure Term (l : Hardware I) (s : Station I) (Y : I → Tokens) (β : I → Badge)
    (z : Stamp M) (i : I) (δ R : ℚ) (P : Tokens) : Prop where
  sub : P ⊆ (s.K i).tokens
  disjoint : Disjoint (Y i) P
  before : (s.K i).Before P (z.text i)
  behind : ∀ b ∈ l.base i P, l.slower i b (β i)
  bound : (Y i).width l.col + P.width l.col ∈ Set.Icc δ R

structure Tested (l : Hardware I) (s : Station I) (Y : I → Tokens) (β : I → Badge)
    (z : Stamp M) (i : I) (δ R : ℚ) (c : ℝ) (p : Batch M.N) : Prop where
  bound : weight M p i ≤ c
  deg : ∀ j, deg (word ((p i).term j)) = ((p i).term j).g
  term (j) : Term l s Y β z i δ R (word ((p i).term j))

theorem tested (hz : z.Final s)
    (hmono : ∀ i, Monotone (l.base i))
    {ι : Type} [Finite ι] {P : ι → Batch M.N}
    (hp : ∀ a, l.Applies M s Y β (P a)) :
    ∃ δ R c, 0 < δ ∧ δ ≤ R ∧
      ∀ᶠ i in s.U.f, ∀ a, Tested l s Y β z i δ R c (P a) := by
  choose δ R pos ha using fun a => (hp a).positive
  choose c hc using fun a => (hp a).bound
  obtain ⟨C, hu⟩ := (Set.finite_range c).bddAbove
  obtain ⟨R', hv⟩ := (Set.finite_range R).bddAbove
  obtain ⟨δ', hpos, hw⟩ : ∃ δ', 0 < δ' ∧ ∀ a, δ' ≤ δ a := by
    rcases isEmpty_or_nonempty ι with hh|hh
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨a, ha⟩ := Finite.exists_min δ
      exact ⟨δ a, pos a, ha⟩
  refine ⟨δ', max R' δ', C, hpos, le_max_right .., eventually_all.mpr fun a => ?_⟩
  have g := hp a
  filter_upwards [hc a, ha a, g.allowed.valid, hz.2 _ g.allowed g.spare,
      g.disjoint, g.behind, g.term] with i wc wp sub before disj behind deg
  refine ⟨wc.trans (hu (Set.mem_range_self a)), deg, fun j => ?_⟩
  have sw : word ((P a i).term j) ⊆ (P a).use i :=
    fun _ h => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩
  exact ⟨sw.trans sub, disj.mono_right sw,
    fun t ht => before t (sw ht), fun b hb => behind b (hmono i sw hb),
    (hw a).trans (wp j).1,
    (wp j).2.trans (le_max_of_le_left (hv (Set.mem_range_self a)))⟩

/-- false for bare context; true for marked. -/
def contexts (z : Stamp M) (Y : I → Tokens) (e : Entry I Idle) (h : Battery M) :
    Bool → Sheet M.N Idle
  | false => paid M Y e h
  | true => marked z Y e

open scoped Ac in
theorem payment (hz : z.Final s) (hy : l.Front s Y β) {h : Battery M}
    (hh : l.Pays M s β h) (e : Entry I Idle) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in s.U.f, ∀ t : Tick M i,
      t.ctx false = Y i → t.ctx true = z.text i ∪ Y i →
      t.rate false = l.rate i (β i) → t.rate true = s.unit z.mark i →
      ∀ a, t.Paid a ((contexts z Y e h a).box i) ε := by
  unfold Hardware.Pays at hh
  filter_upwards [hz.2 _ hy.allowed hy.spare,
      Metric.tendsto_nhds.mp hh ε hε, Metric.tendsto_nhds.mp hz.1.factor ε hε]
    with i before y zc
  rw [Real.dist_eq] at y zc
  intro t y0 y1 r0 r1 a
  cases a with
  | false =>
    refine ⟨?_, fun _ => by rw [y0]; rfl, fun _ => r0.symm ▸ y.le⟩
    exact ⟨inferInstanceAs (Unique Unit)⟩
  | true =>
    refine ⟨⟨(⟨inferInstance, fun _ => Subsingleton.elim ..⟩ : Unique (Unit × Unit))⟩,
      fun _ => ?_, fun _ => ?_⟩
    · rw [y1]
      exact deg_union before.disjoint.symm
    · rw [r1]
      change |(M.bench i).rank (z.aux i ⊗ₒ tUnit _) * s.unit z.mark i - 1| ≤ ε
      rw [Bench.rank_tensor, Bench.rank_unit, mul_one, mul_comm]
      exact zc.le


/-- What needs to be supplied by actual hardware. All the ticks needed, for an
entire range of terms at a time. -/
structure Ticks (s : Station I) (v : Viewer M) (z : Stamp M) (l : Hardware I) : Prop where
  mono (i) : Monotone (l.base i)
  final : z.Final s
  produce {Y : I → Tokens} {β : I → Badge} : l.Front s Y β →
    ∀ {δ R : ℚ}, 0 < δ → δ ≤ R →
    ∃ cap, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.U.f,
      ∃ t : Tick M i, t.Valid (v.lamp i) cap ε ∧
        t.dom = Term l s Y β z i δ R ∧
        t.ctx false = Y i ∧ t.ctx true = z.text i ∪ Y i ∧
        t.rate false = l.rate i (β i) ∧ t.rate true = s.unit z.mark i

theorem Ticks.winds {v : Viewer M} (u : Ticks s v z l) (hy : l.Front s Y β)
    {h : Battery M} (hh : l.Pays M s β h) (e : Entry I Idle)
    {ι : Type} [Finite ι] {P : ι → Batch M.N}
    (hp : ∀ a, l.Applies M s Y β (P a)) :
    Winds s.U v P (fun a => (contexts z Y e h a).box) := by
  obtain ⟨δ, R, c, pos, le, ht⟩ := tested u.final u.mono hp
  obtain ⟨cap, hc⟩ := u.produce hy pos le
  refine ⟨max 1 (max cap c), le_max_left .., fun ε hε => ?_⟩
  filter_upwards [ht, payment u.final hy hh e hε, hc ε hε] with i ti pay ex
  obtain ⟨t, w, dom, y0, y1, r0, r1⟩ := ex
  refine ⟨t, ?_, fun j => ?_, pay t y0 y1 r0 r1⟩
  · exact {w with bound := fun h => le_max_of_le_right (le_max_of_le_left (w.bound h))}
  · exact ⟨⟨by rw [dom]; exact (ti j).term, (ti j).deg⟩,
      le_max_of_le_right (le_max_of_le_right (ti j).bound)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Build
