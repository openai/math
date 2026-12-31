module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Thread
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Listed
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
import OAI.NumberTheory.Langlands.LatticeModifications.Calendar.Plain
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
The Sleeve policy for words.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply Filter
open scoped Topology

open Touchdown Calendar

variable {I : Type} {U : UFrame I} {t : Tempo U} {lit : ℕ → Bool} {A B : I → Tokens}

namespace tailor

private theorem under (a : tailor t lit A) :
    Under U (fun i => (t.design.seq i).n) (fun i => fee (A i)) := a.cheap

theorem empty (t : Tempo U) (lit : ℕ → Bool) :
    tailor t lit (fun _ => ∅) := by
  refine ⟨by simp,?_⟩
  simp only [fee,Finset.sum_empty,zero_div]
  exact tendsto_const_nhds

theorem mono (a : tailor t lit A) (s : ∀ᶠ i in U.f, B i ⊆ A i) : tailor t lit B where
  bright := (a.bright.and s).mono fun _ p _ e => p.1 _ (p.2 e)
  cheap := a.under.mono (s.mono fun _ k => ⟨fee_nonneg _,fee_mono k⟩)

theorem union (a : tailor t lit A) (b : tailor t lit B) :
    tailor t lit (fun i => A i ∪ B i) where
  bright := (a.bright.and b.bright).mono fun _ p _ e =>
    (Finset.mem_union.mp e).elim (p.1 _) (p.2 _)
  cheap := (a.under.add b.under).mono (.of_forall fun _ => ⟨fee_nonneg _,fee_union ..⟩)

/-- In particular ordinary singleton usage, irrespective of lane. -/
theorem plain (lit : ℕ → Bool) (v : t.Valid)
    {F x} (w : HasWidth U F A x) (a : ∀ᶠ i in U.f, (A i).Plain) :
    tailor t lit A :=
  ⟨a.mono fun _ p _ e => .inr (p _ e), under_plain v.design.tendsto w a⟩

theorem sleeve {c : Card U} (e : c.tempo = t) (k : lit c.name = true)
    (a : Budget U c.lane A) (wick : ∀ᶠ i in U.f, Wick.pool (A i)) :
    tailor t lit A := by
  subst t
  refine ⟨(a.lane.and wick).mono fun _ ⟨p,w⟩ z hz => ?_,a.cheap⟩
  rw [(Lane.listed (p hz)).name]
  exact (w z hz).imp_left fun r => ⟨k,r⟩

theorem cover (v : t.Valid) {W : ℕ → I → Tokens} (w : ∀ k, tailor t lit (W k)) :
    ∃ C, tailor t lit C ∧ ∀ k, ∀ᶠ i in U.f, W k i ⊆ C i := by
  have : U.CI := v.ci
  let X k i := (Finset.range k).biUnion fun j => W j i
  have x k : tailor t lit (X k) := by
    induction k with
    | zero => simpa [X] using empty t lit
    | succ k ih => simpa [X,Finset.range_add_one] using (w k).union ih
  obtain ⟨n,p,h⟩ := U.diagonal (fun k => (x k).bright.and
    ((x k).cheap.eventually (ge_mem_nhds (show 0 < (1:ℝ)/(k+1) by positivity))))
  refine ⟨fun i => X (n i) i, ⟨h.mono fun _ g => (g _ le_rfl).1,?_⟩,fun k => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_atTop_add_const_right _ (1:ℝ)
        (tendsto_natCast_atTop_atTop.comp p)).const_div_atTop 1)
      (.of_forall fun _ => div_nonneg (fee_nonneg _) (sq_nonneg _))
      (h.mono fun _ g => (g _ le_rfl).2)
  · exact (p.eventually (eventually_gt_atTop k)).mono fun _ e _ q =>
      Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr e, q⟩

theorem usage_cover (v : t.Valid) {K : I → Kit} (g : Inflating U K)
    {F : Face} {r : I → Set ℕ} {W : ℕ → I → Tokens}
    (w : ∀ k, tailor t lit (W k)) (a : ∀ k, Usage U K F r (W k)) :
    ∃ C, tailor t lit C ∧ Usage U K F r C ∧ ∀ k, ∀ᶠ i in U.f, W k i ⊆ C i := by
  obtain ⟨X,p,e⟩ := cover v w
  obtain ⟨Y,q,d⟩ := g.usage_cover a
  exact ⟨fun i => X i ∩ Y i, p.mono (.of_forall fun _ => Finset.inter_subset_left),
    q.mono (.of_forall fun _ => Finset.inter_subset_right),
    fun k => ((e k).and (d k)).mono fun _ j => Finset.subset_inter j.1 j.2⟩

end tailor

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
