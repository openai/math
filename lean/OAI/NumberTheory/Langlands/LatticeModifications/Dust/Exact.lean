module

public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
import OAI.NumberTheory.Langlands.MeterBasic
import OAI.NumberTheory.Langlands.DustStack
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Enlarge

/-!
# Derivative firmness and fullness from exact nullity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open scoped Ac

open Supply

variable {N : Ac.{0}} [Tensor N]
variable {α : Type} [DecidableEq α]
variable {w : Weave N α} {F : Finset α}
variable {p : Cost N}

theorem Weave.Sharp.firm (h : w.Sharp p F) (m : p.Meter)
    (v : w.toMill.Valid F) (l : w.toMill.Light p.rank F) :
    w.Firm F p := by
  intro A G j hj fit apart
  let H := insert j G
  have s : G ⊆ H := Finset.subset_insert _ _
  have hf : H ⊆ F.powerset := fit.grains
  have fit' : (Cell.mk A G).Fits F :=
    ⟨fit.sub, s.trans hf, fun hi => fit.apart (s hi)⟩
  rw [h _ fit', h _ fit]
  change (w.problem A G G).null p - (w.problem A H H).null p ≤ _
  rw [v.null_extend m l A (Finset.Subset.refl G) s hf]
  refine Mill.derivative _ A H G j m hj ?_
  intro k i hi a
  have jh : j ∈ H := Finset.mem_insert_self _ _
  have ai : CatWords A i (A ∪ i) := ⟨fit'.apart hi,rfl⟩
  have aj : CatWords A j (A ∪ j) := ⟨fit.apart jh,rfl⟩
  have ji : CatWords (A ∪ j) i (A ∪ j ∪ i) :=
    ⟨Finset.disjoint_union_left.mpr ⟨ai.disj, apart i hi⟩, rfl⟩
  have ij : CatWords (A ∪ i) j (A ∪ j ∪ i) :=
    deg_cat (by rw [← ji.add, ← ai.add, ← aj.add, add_right_comm])
  have sf : A ∪ j ∪ i ⊆ F := Finset.union_subset
    (Finset.union_subset fit.sub (Finset.mem_powerset.mp (hf jh)))
    (Finset.mem_powerset.mp (hf (s hi)))
  exact v.emit_comm aj ai ji ij sf hf jh (s hi) (by rintro rfl; contradiction) _ _

namespace Detection
variable {X Y Z T : N}

/-- Strict meter implies lossless = mono (only this direction needed). -/
theorem cancel (s : p.Strict) {f : Mor X Y} (h : p.loss f ≤ 0)
    {a b : Mor T X} (k : a ≫ₐ f = b ≫ₐ f) : a = b := by
  have he : (a-b) ≫ₐ f = 0 := by rw [Mor.sub_seq, k, sub_self]
  exact sub_eq_zero.mp (s.detects _ <|
    ((s.complex he).trans h).antisymm (s.cost_nonneg _))

theorem kernel (s : p.Strict) {i : Mor X Y} {r : Mor Y X} {d : Mor Y Z}
    (split : i ≫ₐ r = aid _) (cyc : i ≫ₐ d = 0)
    (rk : p.rank X = p.loss d) {f : Mor T Y} (h : f ≫ₐ d = 0) :
    f ≫ₐ r ≫ₐ i = f := by
  have ge := s.lift_ge r cyc
  rw [split, s.cost_aid, rk, Cost.loss] at ge
  have hl : p.loss (bip.lift d r) ≤ 0 := by rw [Cost.loss]; linarith
  apply cancel s hl
  apply bip.ext_in
  · simp only [Mor.seq_assoc, bip.lift_fst, cyc, Mor.seq_zero, h]
  · simp only [Mor.seq_assoc, bip.lift_snd, split, Mor.seq_aid]

theorem iso (s : p.Strict) {f : Mor X Y} {g : Mor Y X}
    (h : g ≫ₐ f = aid _) (r : p.rank X = p.rank Y) : f.IsIso := by
  have hl : p.loss f ≤ 0 := by rw [Cost.loss, r, s.split_epi h, sub_self]
  have k : f ≫ₐ g = aid _ := cancel s hl (by simp [h])
  exact (IsoA.mk f g k h).hom_isIso

end Detection

theorem Weave.Sharp.full (h : w.Sharp p F) (s : p.Strict)
    (c : w.Cycles F) : w.Full F where
  toCycles := c
  factor {a} fit {X Z} f k := by
    refine Detection.kernel s ?_ ?_ ?_ k
    · rw [← wr_seq, c.split fit]; exact (tRight Z).map_aid _
    · rw [← wr_seq, c.complex fit]; exact (tRight Z).map_zero _ _
    · rw [s.rank_tensor, s.loss_wr, h a fit]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Dust
