module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Square
public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Loan
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Arsenal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Fresh reserve for centering two packets

* Cover current deficits by a small positive expansion.
* Simultaneously pay for inclusion of a common center: fresh
  words of width y and −y cancel.
* One packetwise expansion and one center suffice. Show they
  lead to genuine spark packets at the strict width.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut

open PIT FullTest Supply Filter Impeller

open Bursary
open scoped Topology

variable {I : Type} {M : Machine I}
variable {s : Station I} {x y : Qty} {m : I → Marker} {a b : Batch M.N}

structure Pool (s : Station I) (y : Qty) (A : I → Tokens) (d : I → Qty) (D C : I → Tokens) : Prop
    extends Tender s D where
  fresh : ∀ᶠ i in s.U.f, Disjoint (A i) (D i)
  early : ∀ᶠ i in s.U.f, ∀ k : Marker, k.word ⊆ (s.K i).tokens → (s.K i).Before (D i) k.word
  center : ∀ᶠ i in s.U.f, C i ⊆ D i ∧ (C i).width = y
  covers : ∀ᶠ i in s.U.f, ∀ c ∈ s.F, d i c ≤ (D i).width c

theorem stock [LoanBank] (g : s.Adjusted) (w : s.F.supports y)
    {A : I → Tokens} (sp : RoleSpare s.U A)
    {d : I → Qty} (t : Tendsto d s.U.f (𝓝 0)) :
    ∃ D C, Pool s y A d D C := by
  obtain ⟨_, h⟩ := g.stock.has_opening
  obtain ⟨C, p, hc⟩ := h.signedAmmo ManyRoles.univ sp w
  obtain ⟨N, q, hn⟩ := h.signedAmmo ManyRoles.univ (sp.union p.spare.roleSpare) w.neg
  have spare := p.spare.roleSpare.union q.spare.roleSpare
  obtain ⟨Z, u⟩ := LoanBank.advance g (sp.union spare) t
  let D i := (C i ∪ N i) ∪ Z i
  have e : ∀ᶠ i in s.U.f, (Z i).width = (D i).width := by
    filter_upwards [u.fresh, hc, hn] with i z ⟨_, _, cw, _⟩ ⟨nd, _, nw, _⟩
    rw [Tokens.width_union (z.mono_left Finset.subset_union_right),
      Tokens.width_union (nd.mono_left Finset.subset_union_right), cw, nw, add_neg_cancel, zero_add]
  refine ⟨D, C, ⟨(p.toAllowed.union q.toAllowed).union u.allowed,
    spare.union u.spare, u.width.congr e⟩, ?_, ?_, ?_, ?_⟩
  · filter_upwards [u.fresh, hc, hn] with i z ⟨c, _⟩ ⟨n, _⟩
    exact Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨c, n.mono_left Finset.subset_union_left⟩,
        z.mono_left Finset.subset_union_left⟩
  · filter_upwards [u.before, hc, hn] with i z ⟨_, _, _, c⟩ ⟨_, _, _, n⟩ k r
    exact ((c k r).union_left (n k r)).union_left (z k r)
  · exact hc.mono fun _ c => ⟨Finset.subset_union_left.trans Finset.subset_union_left, c.2.2.1⟩
  · filter_upwards [u.covers, e] with i z h c hc
    rw [← h]
    exact le_trans (le_max_right ..) (z c hc).le

def shortfall (y : Qty) (a : Batch M.N) (i : I) (c : Col) (j : Option (a i).idx) :=
  j.elim 0 (fun j => y c - (word ((a i).term j)).width c)

def deficit (y : Qty) (a : Batch M.N) (i : I) (c : Col) :=
  Finset.univ.sup' Finset.univ_nonempty (shortfall y a i c)

theorem cap (i c j) : shortfall y a i c j ≤ deficit y a i c :=
  Finset.le_sup' _ (Finset.mem_univ j)

theorem deficit_small (ha : Spark s x (coord y) m a) :
    Tendsto (deficit y a) s.U.f (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun c => tendsto_order.mpr
    ⟨fun _ h => .of_forall fun i => h.trans_le (cap i c none), ?_⟩
  intro ε h
  filter_upwards [ha.widths c (ε : ℝ) (Rat.cast_pos.mpr h)] with i g
  apply (Finset.sup'_lt_iff _).mpr
  rintro (_ | j) _
  · exact h
  change _ - _ < _
  rw [← Rat.cast_lt (K := ℝ), Rat.cast_sub]
  exact (abs_lt.mp (by rw [abs_sub_comm]; exact g j)).2

theorem retint_spark (g : s.Adjusted) (w : s.F.White y)
    (h : Spark s x (coord y) m a)
    {A : I → Tokens} (allowed : Allowed s.U s.K s.F A) (sp : RoleSpare s.U A)
    {W : ∀ i, (a i).idx → Tokens}
    (tick : ∀ᶠ i in s.U.f, ∀ j, W i j ⊆ A i ∧ s.F.supports (W i j).width ∧
      (s.K i).Marked (W i j) (m i) ∧ y ≤ (W i j).width)
    (widths : ∀ c ε, 0 < ε → ∀ᶠ i in s.U.f, ∀ j, |(W i j).widthR c - coord y c| < ε) :
    Spark s y (coord y) m (fun i => retint (a i) (W i)) := by
  let b : Batch M.N := fun i => retint (a i) (W i)
  have k : ∀ᶠ i in s.U.f, b.use i ⊆ A i :=
    tick.mono fun i t => b.use_subset i (fun j => by rw [retint_word]; exact (t j).1)
  refine ⟨⟨allowed.mono k, ?_, h.slots, ?_, h.positive, h.mass⟩, w, ?_, ?_, h.gate, sp.mono k⟩
  · filter_upwards [tick] with i t j
    dsimp only
    rw [retint_word]
    obtain ⟨_, s, m, l⟩ := t j
    exact ⟨rfl, s, w.nonneg.trans l, m⟩
  · simp only [retint_word]; exact widths
  · filter_upwards [tick] with i t j
    rw [retint_word]
    exact (t j).2.2.2
  · exact fun _ => Rat.cast_le.mpr (le_add_of_nonneg_right g.pad)

@[expose] public section

abbrev taller (a : Batch M.N) (D : I → Tokens) : Batch M.N :=
  fun i => boost (a i) (D i)

abbrev centered (a : Batch M.N) (C : I → Tokens) : Batch M.N :=
  fun i => center (a i) (C i)

structure Ride (s : Station I) (y : Qty) (m : I → Marker)
    (a : Batch M.N) (D C : I → Tokens) : Prop where
  top : Spark s y (coord y) m (taller a D)
  hub : Spark s y (coord y) m (centered a C)
  ready : ∀ᶠ i in s.U.f, Ready (a i) (D i)
  gap : ∀ᶠ i in s.U.f, ∀ j, C i ⊆ word ((a i).term j) ∪ D i ∧
    (C i).width ≤ (word ((a i).term j) ∪ D i).width

end

abbrev high (a : Batch M.N) (D : I → Tokens) (i) (j) :=
  word ((a i).term j) ∪ D i

variable {D C : I → Tokens}

theorem ride (g : s.Adjusted) (w : s.F.White y)
    (h : Spark s x (coord y) m a)
    {A : I → Tokens} {d : I → Qty}
    (p : Pool s y A d D C)
    (sub : ∀ i, a.use i ⊆ A i)
    (covers : deficit y a ≤ d) :
    Ride s y m a D (fun i => C i ∪ (m i).word) := by
  let Q i := C i ∪ (m i).word
  have ready : ∀ᶠ i in s.U.f, Ready (a i) (D i) := by
    filter_upwards [h.terms, p.fresh] with i t e
    exact ⟨fun j => (t j).1, fun j => e.mono_left ((a.subset_use i j).trans (sub i))⟩
  have t : ∀ᶠ i in s.U.f, ∀ j,
      Q i ⊆ high a D i j ∧ (s.K i).Marked (Q i) (m i) ∧ (Q i).width = y ∧
      s.F.supports (high a D i j).width ∧ (s.K i).Marked (high a D i j) (m i) ∧
      y ≤ (high a D i j).width := by
    filter_upwards [ready, h.allowed.valid, h.terms, p.width.current, p.center, p.covers, p.early]
      with i r v t ds ⟨cc, cw⟩ l e j
    obtain ⟨_, supp, _, mk⟩ := t j
    have bef := e _ (mk.subset.trans ((a.subset_use i j).trans v))
    have cb := bef.mono cc (Finset.Subset.refl _)
    have hs : s.F.supports (high a D i j).width := by
      rw [Tokens.width_union (r.fresh j)]
      exact supp.add ds
    refine ⟨Finset.union_subset (cc.trans Finset.subset_union_right)
      (mk.subset.trans Finset.subset_union_left),
      cb.marked, ?_, hs, mk.union bef, ?_⟩
    · rw [Tokens.width_union cb.disjoint, cw, Marker.width, add_zero]
    intro c
    by_cases hc : c ∈ s.F
    · rw [Tokens.width_union (r.fresh j), Pi.add_apply]
      exact sub_le_iff_le_add'.mp ((cap i c (some j)).trans ((covers i c).trans (l _ hc)))
    · rw [w.supports c hc, hs c hc]
  have inc (i j) : high a D i j ⊆ a.use i ∪ D i :=
    Finset.union_subset_union (a.subset_use i j) (Finset.Subset.refl _)
  have usage := h.allowed.union p.allowed
  have spare := h.spare.union p.spare
  refine ⟨retint_spark g w h usage spare (t.mono fun i k j => ⟨inc i j, (k j).2.2.2⟩) ?_,
    retint_spark g w h usage spare (W := fun i _ => Q i) ?_ ?_, ready,
    t.mono fun _ k j => ⟨(k j).1, (k j).2.2.1.le.trans (k j).2.2.2.2.2⟩⟩
  · intro c ε hε
    have tend : Tendsto (fun i => (D i).widthR c) s.U.f (𝓝 0) := by
      have h := Rat.isEmbedding_coe_real.tendsto_nhds_iff.mp
        (tendsto_pi_nhds.mp p.width.tendsto c)
      rw [Pi.zero_apply, Rat.cast_zero] at h
      exact h
    filter_upwards [h.widths c _ (half_pos hε), Metric.tendsto_nhds.mp tend _ (half_pos hε), ready]
      with i f k r j
    rw [Real.dist_eq, sub_zero] at k
    rw [Tokens.widthR, Tokens.width_union (r.fresh j), Pi.add_apply, Rat.cast_add,
      add_sub_right_comm]
    exact lt_of_le_of_lt (abs_add_le ..) ((add_lt_add (f j) k).trans_eq (add_halves _))
  · filter_upwards [t] with i z j
    obtain ⟨u, m, e, _⟩ := z j
    rw [e]
    exact ⟨u.trans (inc _ _), w.supports, m, le_rfl⟩
  · intro c ε hε
    filter_upwards [t] with i z j
    rwa [Tokens.widthR, (z j).2.2.1, coord, sub_self, abs_zero]

public theorem reserve [LoanBank] (g : s.Adjusted) (w : s.F.White y)
    (ha : Spark s x (coord y) m a) (hb : Spark s x (coord y) m b) :
    ∃ D C, Ride s y m a D C ∧ Ride s y m b D C ∧ (∀ᶠ i in s.U.f, 0 ≤ (D i).width) := by
  let d := deficit y a ⊔ deficit y b
  have t : Tendsto d s.U.f (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    have q := (tendsto_pi_nhds.mp (deficit_small ha) c).max (tendsto_pi_nhds.mp (deficit_small hb) c)
    rw [max_self] at q
    exact q
  obtain ⟨D, C, p⟩ := stock g w.supports (ha.spare.union hb.spare) (d := d) t
  exact ⟨_, _, ride g w ha p (fun _ => Finset.subset_union_left) le_sup_left,
    ride g w hb p (fun _ => Finset.subset_union_right) le_sup_right, p.width.le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut
