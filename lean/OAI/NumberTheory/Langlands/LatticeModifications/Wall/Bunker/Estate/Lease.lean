module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.EnergyCrop
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.OrchardEstate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLedger
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard

/-!
# Taking an orchard

An estate `E` along with a ledger `D` gives an orchard with fees measured
in common units. The `pay` prediction is the vertical energy delta.
A `leak` is a certificate to bound price increases using mass on the
strict reading set and an interior curve strictly dominating the
target curvature.
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
open Pillar

open VDivR
variable {R : Roster} {S : Shape R}
variable {B : Bunker S}

namespace Estate

variable {σ : Type} (E : B.Estate σ) (D : B.Ledger)

/-- Model energy. This is definitionally
`(D.crop i).delta (B.depth i) (E.L i x) d e`. -/
def invoice (i) (x : σ → ℝ) (d e : B.Fee i) : ℝ :=
  (D.crop i).delta (B.depth i) (E.L i x) d e

/-- Strict comparison reading set mass. -/
def overhead (D : B.Ledger) (i) (d e : B.Fee i) (P : B.Line i) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p =>
      ((D.crop i).row p).eval d < ((D.crop i).row p).eval e),
    (D.crop i).load P p

def leak (x : σ → ℝ) (a b : B.Site → ℝ) (r : ℝ) : Prop :=
  ∃ i d e P, ∃ k : ℝ,
    B.fee i d = a ∧ B.fee i e = b ∧
    Effective (e-d) ∧
    0 < k ∧ Effective (d + k • scalar _ - e) ∧
    P ∈ (B.M i).special.gd.positive ∧
    P - E.H i x e ∈ (B.M i).special.gd.positive ∧
    B.depth i * k * overhead D i d e P < r

/-- Evaluate at any stage. `limUnder` is only used for an eventually
constant family (on costs). -/
@[instance_reducible] def orchard : Orchard σ where
  S := B.Site
  costs := B.costs
  wide := E.wide
  credit := E.credit
  weak := E.weak
  hot := E.hot
  dim := B.dim
  gross x := limUnder B.skyfilter fun i => (D.crop i).gross (E.L i x)
  pay x a := limUnder B.skyfilter fun i => E.invoice D i x 0 (B.rep i a)
  leak := E.leak D

variable {E}

lemma live_at {i x d} (w : E.wide x) (h : ¬ E.credit → Effective d)
    (hw : E.H i x d ∈ (B.M i).special.gd.weak) :
    (E.orchard D).Live x (B.fee i d) :=
  ⟨w, ⟨B.fee_mem i d, fun c => nonneg_fee (h c)⟩, E.weak_at hw⟩

variable {D}

namespace Sound

variable (s : E.Sound)
include s

lemma valid_at (i d) :
    (E.orchard D).Valid (B.fee i d) ↔ (¬ E.credit → Effective d) :=
  ⟨fun h c => (s.fee_nonneg d).mp (h.nonneg c),
   fun h => ⟨B.fee_mem i d, fun c => nonneg_fee (h c)⟩⟩

lemma eventually_valid {a} (h : (E.orchard D).Valid a) :
    ∀ᶠ i in B.skyfilter, B.Has i a ∧ (¬ E.credit → Effective (B.rep i a)) := by
  filter_upwards [s.eventually_has h.mem] with i hi
  exact ⟨hi, (s.valid_at (D := D) _ _).mp (by rw [hi]; exact h)⟩

variable (p : D.Paid)
include p

lemma gross (i) (x) :
    (E.orchard D).gross x = (D.crop i).gross (E.L i x) := by
  have := s.neBot
  unfold orchard
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [B.eventually_below i] with j h
  obtain ⟨_, hf⟩ := h
  rw [← s.pull hf, p.gross hf]

lemma gross_H (i) (x d) :
    (E.orchard D).gross x = (D.crop i).gross (E.H i x d) := by
  rw [s.gross p i, H, sub_eq_add_neg, ← map_neg, (p.honest i).gross_add_cl]

lemma gross_nonneg {x} (hx : E.wide x) : 0 ≤ (E.orchard D).gross x := by
  obtain ⟨i,d,h⟩ := s.access hx
  rw [s.gross_H p i x d]
  exact (p.honest i).gross_nonneg (GD.positive_weak h)

lemma invoice_move {i j f} (hf : f ∈ B.moves i j) (x d e) :
    E.invoice D j x (f.fee d) (f.fee e) = E.invoice D i x d e := by
  unfold invoice Farm.Crop.delta
  rw [p.dim i, p.dim j]
  refine congrArg (· / _) (Finset.sum_congr rfl fun k _ => ?_)
  have h := p.preserves hf
    (List.replicate (B.dim-k) (E.H i x d) ++ List.replicate k (E.H i x e))
    (fun y => y (e-d))
  simpa only [List.map_append, List.map_replicate, s.pull_H hf, map_sub] using! h

lemma pay (i) (x d) :
    (E.orchard D).pay x (B.fee i d) = E.invoice D i x 0 d := by
  have := s.neBot
  unfold orchard
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [B.eventually_below i] with j h
  obtain ⟨_, hf⟩ := h
  rw [s.rep_eq (fee_move hf d), ← s.invoice_move p hf, map_zero]

end Sound
end Estate
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
