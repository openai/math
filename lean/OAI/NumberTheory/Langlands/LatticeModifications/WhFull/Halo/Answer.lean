module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo.Crop
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Catalyst
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Halo reading

Say we are defending a wage in palette F via ordinary challenger
plate Q. Then we can defend also against ordinary challenges in a
wider palette H with marks still fitting F, via extending Q by
rewarding **all** off-F steps at their direct mint insertion price.

* `prune` removes off-F steps.
* `Answers`: wage defense via a challenger plate (cf. FairCut).
* `HaloLaw`: reduce to the pruned challenge.
* Packet and width lemmas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo

open PIT FullTest Supply Filter Bursary FairCut
open scoped Ac

section
variable {I : Type} {M : Machine I}

/-- Year by year: crop each word. -/
@[implicit_reducible]
def prune (F : Face) (a : Batch M.N) : Batch M.N := fun i =>
  ⟨(a i).idx, fun j => ⟨deg (crop F (a.words i j)), ((a i).term j).aux⟩⟩

def FitsInside (U : UFrame I) (F : Face) (a : Batch M.N) : Prop :=
  ∀ᶠ i in U.f, (a.use i).Fits F

end

open Emission Oriel

section
variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {m : T.Records} {q : Batch (x.machine m).N}

/-- Wage defended against packet `a`, pricing the challenger via Q.
The palette parameter F is just for writing the station in Neutral;
it does not affect the field types (definitionally). -/
structure Answers (F : Face) (h : Ok U m q) (Q : Plate (x.lamp m)) (a : Batch (x.machine m).N)
    (wage : Sb (vault U m h)) : Prop where
  honors (f : Tape (x.machine m) a q) : f.Neutral (m.station U F) (x.lamp m) →
    Honors h Q f wage
  ratifies (E) (f : Tape (x.machine m) (amp E a) (amp E q)) : Normalized U (x.lamp m) E f →
    Ratifies h Q E f wage

end

class HaloLaw : Prop where
  /-- Reduction to a palette-pruned challenge, at fixed width target
  and marker. -/
  extend_price [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {m : T.Records} {q : Batch (x.machine m).N}
      {F H : Face} {y : Qty} {g : I → Marker} {u : Fleet (x.machine m)} {Q : Plate (x.lamp m)}
      {a : Batch (x.machine m).N} {h : Ok U m q} {wage : Sb (vault U m h)} :
    Wing F H y → Aboard (m.station U H) (x.lamp m) →
    (∀ i, (x.lamp m i).Balanced) → Funded U m.kit u →
    Twinkle (m.station U H) (coord y) g a → Plain U a →
    Answers F h Q (prune F a) wage →
    Answers H h (extendPrice F Q u) a wage

variable {I : Type} {M : Machine I} {s : Station I} {F : Face}
    {a : Batch M.N} {y : Qty} {g : I → Marker}

theorem fits_splits {q : Batch M.N} {U} {K} (narrow : Allowed U K F q.use)
    (sp : Splits U a q) : FitsInside U F a := by
  filter_upwards [narrow.fits, sp] with i k ⟨e, h⟩
  exact k.mono (a.use_subset i fun j => (h j).1.trans (q.subset_use i (e j)))

theorem prune_word {i : I} (j) : word ((prune F a i).term j) = crop F (a.words i j) :=
  word_of rfl

theorem prune_sub {U : UFrame I} : ∀ᶠ i in U.f, (prune F a).use i ⊆ a.use i :=
  .of_forall fun i => (prune F a).use_subset i fun j => by
    rw [prune_word]
    exact crop_subset.trans (a.subset_use i j)

theorem prune_plain {U} (p : Plain U a) : Plain U (prune F a) :=
  p.mono fun i pl j => by
    rw [Batch.words, prune_word]
    exact crop_plain (pl j)

private theorem prune_support {U} (p : Plain U a) :
    ∀ᶠ i in U.f, ∀ j, F.supports (word ((prune F a i).term j)).width :=
  p.mono fun i pl j => by
    rw [prune_word]
    exact crop_support (pl j)

theorem prune_twinkle (w : Wing F s.F y) (t : Twinkle s (coord y) g a)
    (p : Plain s.U a) : Twinkle s (coord y) g (prune F a) := by
  refine ⟨t.allowed.mono prune_sub, ?_, t.slots, ?_, t.positive, t.mass⟩
  · filter_upwards [t.terms, p] with i h pl j
    obtain ⟨_, _, n, m⟩ := h j
    dsimp only
    rw [prune_word]
    exact ⟨rfl, (crop_support (pl j)).mono w.subset, crop_nonneg (pl j) n, crop_marked m⟩
  intro c ε pos
  by_cases hc : c ∈ F
  · exact (t.widths c ε pos).mono fun i h j => by
      rw [prune_word, Tokens.widthR, crop_width hc]
      exact h j
  exact (prune_support (F := F) p).mono fun i h j => by
    rw [Tokens.widthR, h j c hc, coord, w.white.supports c hc, sub_self, abs_zero]
    exact pos

theorem prune_narrow (w : Wing F s.F y) (t : Twinkle s (coord y) g a)
    (p : Plain s.U a) (f : FitsInside s.U F a) (d) :
    Twinkle {s with F := F, starts := d} (coord y) g (prune F a) := by
  have h := prune_twinkle w t p
  refine ⟨⟨h.allowed.valid, (f.and prune_sub).mono (fun _ z => z.1.mono z.2)⟩,
    ?_, ?_, h.widths, ?_, h.mass⟩
  · exact (h.terms.and (prune_support p)).mono fun _ z j =>
      ⟨(z.1 j).1, z.2 j, (z.1 j).2.2⟩
  · exact h.slots.mono fun _ z => z.trans w.slots.symm
  · intro r hr
    obtain ⟨k, pos⟩ := w.white.positive r hr
    exact ⟨k, Classical.byContradiction (fun n => pos.ne' (w.white.supports _ n)),
      Rat.cast_pos.mpr pos⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo
