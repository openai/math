module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pair.Band
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Span
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Stabilize
import Mathlib.Data.Fintype.Prod

/-!
# Extracting a symmetric table from transverse shifts

Here the alphabet `M` is a finite `R`-module, `B` a feasible support
spanning a submodule of maximal size, `t` transverse (`Spare`). For a
shift in direction `t`, we use `back`: the shifted-back hulls of the
various atoms. We fix table entries by shrinking a horizontal band,
rather than constructing a measurement of linear forms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Pair

variable {L W : Type} [CompleteLattice L] [Ranked L] [CompleteLattice W] [Ranked W]
variable {p : Pair L W}
  {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {r : Label L M}

/-- Shift properties used in fixing. `center` records the central `c` label. -/
structure Shift (R : Type) [CommRing R] [Module R M]
    (p : Pair L W) (r : Label L M) (t : M) where
  center : Label W R
  back : M → L
  split_lo (x) : center.Splits (p.lo x)
  split_hi (x) : center.Splits (p.hi x)
  splitBack_lo (a) : (r.push p.hi).Splits (p.lo (back a))
  splitBack_hi (a) : (r.push p.lo).Splits (p.hi (back a))
  law_lo (a c) : p.lo (r.atom a) ⊓ center.atom c ≤ p.hi (back (a + c • t))
  law_hi (a c) : p.hi (r.atom a) ⊓ center.atom c ≤ p.lo (back (a + c • t))
  feasible {x : L} (hx : x ≠ ⊥) {C} : (∀ a ∈ C, x ≤ back a) → p.Feasible r C

namespace Shift

variable {t : M} {B : Set M}
  (g : Shift R p r t) (k : p.Optimal) (d : p.Diagonal r)
  (sp : Spare R B t) (small : ∀ C, p.Feasible r C → size R C ≤ size R B)

variable [RankCC L] [Finite R]

include k d

/-- A desired label `a` can be hit low with the given cut `v` high, on some
central sector `c`. -/
private lemma hit {v : L} (hv : v ≠ ⊥) (s : (r.push p.lo).Splits (p.hi v))
    {a} (ha : v ≤ p.hull (r.atom a)) :
    ∃ (c : R) (w : W), w ≠ ⊥ ∧ w ≤ p.lo (r.atom a) ∧ w ≤ p.hi v ∧
      w ≤ g.center.atom c := by
  obtain ⟨c, hc⟩ := ((g.split_hi v).inf (g.split_lo (r.atom a))).hit (k.hit d s hv ha)
  exact ⟨c, _, hc, inf_le_left.trans inf_le_right, inf_le_left.trans inf_le_left,
    inf_le_right⟩

private lemma hit₂ {u : L} (h : p.Band r B u) (a b : B) :
    ∃ (c : R) (w : W), w ≠ ⊥ ∧ w ≤ p.lo (u ⊓ r.atom a) ∧
      w ≤ p.hi (u ⊓ r.atom b) ∧ w ≤ g.center.atom c := by
  have hs : (r.push p.lo).Splits (p.hi (u ⊓ r.atom b)) := by
    rw [map_inf]
    exact (h.flat.switch r h.split).inf (d.symm.atom b)
  obtain ⟨c, w, hw, ha, hv, hc⟩ := g.hit k d (k.band_hit d h b) hs
    (inf_le_left.trans (h.cover _ a.2))
  refine ⟨c, w, hw, ?_, hv, hc⟩
  rw [map_inf, h.flat]
  exact le_inf (hv.trans (p.hi_mono inf_le_left)) ha

variable [Finite M]
include sp small

/-- Shifts on the same sector are unique, even if witnessed by
any nonzero intersection with the band.

Key argument: suppose two shifted hulls are hit. Shrink to a nonzero
cut stable for more shifted hull tests. For every member of B, some
shifted version now registers, by a pair hit. Thus the span of shifted
versions also avoids the shift line, so the two shifts had to agree. -/
theorem unique {u : L} (h : p.Band r B u) (a : M) {c c' : R}
    (h0 : u ⊓ g.back (a + c • t) ⊓ g.back (a + c' • t) ≠ ⊥) :
    c = c' := by
  let spl (v) := (r.push p.lo).Splits (p.hi v)
  obtain ⟨v, hv, ⟨nv, sv⟩, stable⟩ :=
    stabilize (fun v => v ≠ ⊥ ∧ spl v) (fun v x => v ≤ g.back x)
      (fun _ _ e _ => e.trans) _ ⟨h0, by
        unfold spl
        rw [map_inf, map_inf]
        exact ((h.flat.switch r h.split).inf (g.splitBack_hi _)).inf (g.splitBack_hi _)⟩
  let C := {x | v ≤ g.back x}
  have vu : v ≤ u := (hv.trans inf_le_left).trans inf_le_left
  have cover : ∀ b ∈ B, ∃ d : R, b + d • t ∈ C := by
    intro b hb
    obtain ⟨e, w, hw, hw₁, hw₂, hc⟩ := g.hit k d nv sv (vu.trans (h.cover b hb))
    have hw' : w ≤ p.hi (v ⊓ g.back (b + e • t)) := by
      rw [map_inf]
      exact le_inf hw₂ ((le_inf hw₁ hc).trans (g.law_lo b e))
    exact ⟨e, stable _ _ inf_le_left
      ⟨fun eq => hw (le_bot_iff.mp (by rwa [eq, map_bot] at hw')),
       by unfold spl; rw [map_inf]; exact sv.inf (g.splitBack_hi _)⟩ inf_le_right⟩
  have spC := sp.shift cover (small C (g.feasible nv (fun _ hx => hx)))
  exact spC.same
    (Submodule.subset_span (show a + c • t ∈ C from (hv.trans inf_le_left).trans inf_le_right))
    (Submodule.subset_span (show a + c' • t ∈ C from hv.trans inf_le_right))

/-- Fix a single table entry by taking a hull from a suitable low cut. -/
private lemma fixEntry {u : L} (h : p.Band r B u) (a b : B) :
    ∃ v ≤ u, p.Band r B v ∧
      ∃ c : R, v ⊓ r.atom b ≤ g.back (a.val + c • t) := by
  obtain ⟨c, w, hw, ha, hb, hc⟩ := g.hit₂ k d h a b
  let y := (u ⊓ r.atom a) ⊓ g.back (b.val + c • t)
  have hy : y ≤ u ⊓ r.atom a := inf_le_left
  have hwu : p.hull y ≤ u := (k.hull_le_flat h.flat).mpr (hy.trans inf_le_left)
  have hwy : w ≤ p.lo y := by
    unfold y
    rw [map_inf]
    exact le_inf ha ((le_inf (hb.trans (p.hi_mono inf_le_right)) hc).trans (g.law_hi b c))
  have s : (r.push p.hi).Splits (p.lo y) := by
    unfold y
    rw [map_inf, map_inf, h.flat]
    exact ((h.split.push _).inf (d.atom a)).inf (g.splitBack_lo _)
  have ny : y ≠ ⊥ := fun eq => hw (le_bot_iff.mp (by rwa [eq, map_bot] at hwy))
  refine ⟨_, hwu,
    ⟨k.hull_flat _, k.hull_splits s, ne_bot_of_le_ne_bot ny (k.le_hull _),
      fun b hb => hwu.trans (h.cover b hb)⟩, c, ?_⟩
  -- Suffices to see the inclusion on the low cut itself, by extension.
  refine k.extend (e := r.ev {b.val}) (s {b.val}) ?_
  change p.lo y ⊓ p.hi (r.atom b) ≤ _
  -- Test on the central sectors.
  refine ((g.split_lo y).inf (g.split_hi (r.atom b))).test fun c' => ?_
  let z := p.lo y ⊓ p.hi (r.atom b) ⊓ g.center.atom c'
  change z ≤ _
  have za : z ≤ p.lo (r.atom a) :=
    (inf_le_left.trans inf_le_left).trans (p.lo_mono (hy.trans inf_le_right))
  have zc : z ≤ g.center.atom c' := inf_le_right
  have zb : z ≤ p.lo (g.back (b.val + c' • t)) :=
    (le_inf (inf_le_left.trans inf_le_right) zc).trans (g.law_hi b c')
  have zb' : z ≤ p.lo (u ⊓ g.back (b.val + c • t) ⊓ g.back (b.val + c' • t)) := by
    rw [map_inf]
    exact le_inf ((inf_le_left.trans inf_le_left).trans (p.lo_mono
      (inf_le_inf inf_le_left le_rfl))) zb
  by_cases hz : z = ⊥
  · exact hz.le.trans bot_le
  have heq : c = c' :=
    g.unique k d sp small h b (fun eq => hz (le_bot_iff.mp (by rwa [eq, map_bot] at zb')))
  exact (le_inf za zc).trans (heq.symm ▸ g.law_lo a c')

/-- Extraction on a prescribed feasible set maximizing span. The
last property is our reading rule; it will give the name of every
sector `c` from just two letters, also in other joint diagrams. -/
theorem extract (hb : p.Feasible r B) :
    ∃ u, p.Band r B u ∧ ∃ table : B → B → R,
      (∀ a b, table a b = table b a) ∧ size R (Set.range table) ≤ size R B ∧
      ∀ a b : B, ∀ c : R,
        u ⊓ r.atom b ⊓ g.back (a.val + c • t) ≠ ⊥ → table a b = c := by
  obtain ⟨x, hx⟩ := hb
  obtain ⟨u, -, hu, stable⟩ := stabilize (p.Band r B)
    (fun v (ab : B × B) => ∃ c : R, v ⊓ r.atom ab.2 ≤ g.back (ab.1.val + c • t))
    (by
      rintro v y e _ ⟨c, hc⟩
      exact ⟨c, (inf_le_inf e le_rfl).trans hc⟩)
    x hx
  have fixed (a b : B) : ∃ c : R, u ⊓ r.atom b ≤ g.back (a.val + c • t) := by
    obtain ⟨v, hv, h, yes⟩ := g.fixEntry k d sp small hu a b
    exact stable (a, b) v hv h yes
  choose table ht using fixed
  have read (a b : B) (c : R)
      (hc : u ⊓ r.atom b ⊓ g.back (a.val + c • t) ≠ ⊥) : table a b = c :=
    g.unique k d sp small hu a
      (ne_bot_of_le_ne_bot hc (inf_le_inf (le_inf inf_le_left (ht a b)) le_rfl))
  refine ⟨u, hu, table, ?_, ?_, read⟩
  · intro a b
    obtain ⟨c, w, hw, ha, hb, hc⟩ := g.hit₂ k d hu a b
    refine (read a b c ?_).trans (read b a c ?_).symm
    · have : w ≤ p.hi (u ⊓ r.atom b ⊓ g.back (a.val + c • t)) := by
        rw [map_inf]
        exact le_inf hb ((le_inf (ha.trans (p.lo_mono inf_le_right)) hc).trans (g.law_lo a c))
      exact fun eq => hw (le_bot_iff.mp (by rwa [eq, map_bot] at this))
    · have : w ≤ p.lo (u ⊓ r.atom a ⊓ g.back (b.val + c • t)) := by
        rw [map_inf]
        exact le_inf ha ((le_inf (hb.trans (p.hi_mono inf_le_right)) hc).trans (g.law_hi b c))
      exact fun eq => hw (le_bot_iff.mp (by rwa [eq, map_bot] at this))
  · refine sp.table _ (fun b => small _ (g.feasible (k.band_hit d hu b) ?_))
    rintro _ ⟨a, rfl⟩
    exact ht a b

end Shift
end Pair

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
