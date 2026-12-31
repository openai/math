module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dock
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-!
# Dock: repeating tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dock

open scoped Ac
open Filter
open Supply
open scoped Topology

variable [Serre.Available.{0}] {I J : Type} {s : Station I} {t : Station J}
  {M : Machine I} {N : Machine J} {b : s.U.Branch t.U}
  {p : Lamps M} {q : Lamps N} {d : Dock s t b p q}
  {x : Qty} {A Y : I → Tokens} {m : I → Marker}

namespace Safe

omit [Serre.Available] in
theorem before {K L : Kit} {P Q : Tokens} (e : K ≤ L)
    (p : P ⊆ K.tokens) (q : Q ⊆ K.tokens) (w : K.Before P Q) :
    L.Before P Q := by
  intro i hi j hj
  have H := w i hi j hj
  unfold Kit.score at H
  rwa [e.2 _ (p hi), e.2 _ (q hj)] at H

variable (h : d.Safe)

include h

theorem allowed (w : Allowed s.U s.K s.F A) :
    Allowed t.U t.K t.F (A ∘ b.base) where
  valid := by
    filter_upwards [h.kit, b.tendsto.eventually w.valid] with j e v
    exact v.trans e.1
  fits := h.face ▸ b.tendsto.eventually w.fits

theorem near {y} (w : Near s y x) : Near t (y ∘ b.base) x where
  supports := h.face ▸ w.supports
  current := h.face ▸ b.tendsto.eventually w.current
  le := b.tendsto.eventually w.le
  upper c ε he := by
    filter_upwards [b.tendsto.eventually (w.upper c ε he)] with j wj
    exact wj.trans (by gcongr; exact h.pad)

theorem mark (w : OrdMark s x A m) : OrdMark t x (A ∘ b.base) (m ∘ b.base) where
  white := h.face ▸ w.white
  width := h.near w.width
  allowed := h.allowed w.allowed
  marked := by
    filter_upwards [h.kit, b.tendsto.eventually w.allowed.valid, b.tendsto.eventually w.marked]
      with j e v wj
    exact ⟨⟨wj.1.subset, before e (Finset.sdiff_subset.trans v) (wj.1.subset.trans v)
      wj.1.before⟩, wj.2.trans (congrArg _ h.face)⟩
  gate := by
    filter_upwards [b.tendsto.eventually w.gate] with j hj
    exact fun hf => h.batch.trans (hj (h.face.symm ▸ hf))
  trim := h.trim A w.trim
  plain := b.tendsto.eventually w.plain

theorem fits (w : OrdMark s x A m) (y : Allowed s.U s.K s.F Y) (f : Fits s A m Y) :
    Fits t (A ∘ b.base) (m ∘ b.base) (Y ∘ b.base) where
  disj := b.tendsto.eventually f.disj
  before := by
    filter_upwards [h.kit, b.tendsto.eventually w.allowed.valid, b.tendsto.eventually w.marked,
      b.tendsto.eventually y.valid, b.tendsto.eventually f.before] with j e v wj yj fj
    exact before e yj (wj.1.subset.trans v) fj

end Safe

omit [Serre.Available] in
/-- An old statistic that repeats up to o(old unit) on almost all
fibers transfers normalized limits (normalized here to the old unit). -/
theorem divided {old : I → ℝ} {new : J → ℝ} {l : ℝ}
    (r : ∀ᶠ i in s.U.f, Tendsto new (b.over i).f (𝓝 (old i)))
    (h : Tendsto (fun j => new j / s.unit m (b.base j)) t.U.f (𝓝 l)) :
    Tendsto (fun i => old i / s.unit m i) s.U.f (𝓝 l) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [r, b.assemble (P := fun i j => dist (new j / s.unit m i) l < ε/2) |>.mp
    (Metric.tendsto_nhds.mp h _ (half_pos he))] with i hr hi
  obtain ⟨j, hx, hy⟩ := (hi.and (Metric.tendsto_nhds.mp (hr.div_const (s.unit m i)) _
    (half_pos he))).exists
  rw [dist_comm] at hy
  exact (dist_triangle _ (new j / s.unit m i) _).trans_lt
    ((add_lt_add hy hx).trans_eq (add_halves ε))

theorem Safe.small (h : d.Safe) (w : OrdMark s x A m)
    {old : ∀ i, (p i).C} {new : ∀ j, (q j).C}
    (sm : Small t q (m ∘ b.base) new)
    (r : ∀ᶠ i in s.U.f, Tendsto (fun j => (q j).ν (new j))
      (b.over i).f (𝓝 ((p i).ν (old i)))) : Small s p m old := by
  obtain ⟨C, hc⟩ := h.scale w
  apply divided r
  unfold Small at sm
  have bigger := sm.mul_const C
  rw [zero_mul] at bigger
  have nn (j) : 0 ≤ (q j).ν (new j) := mul_nonneg (q j).pos.le ((len _).nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bigger
    (.of_forall fun j => div_nonneg (nn j) (s.unit_pos ..).le) ?_
  filter_upwards [hc] with j hj
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (s.unit_pos ..) (t.unit_pos ..), mul_assoc]
  exact mul_le_mul_of_nonneg_left hj (nn j)
