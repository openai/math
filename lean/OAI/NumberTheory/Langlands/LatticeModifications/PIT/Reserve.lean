module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.VigilSight
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Split

/-!
# Finite stock for width-bounded words

Single station assumption (`Reserve`) used in Ward bounds. Brightness
of even the flattened bare years suffices to extract this simultaneously
in most rows, per fixed box; no uniformity of the moduli of row volumes
is required.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Topology

variable {I : Type}

def Reserve (s : Station I) (M : Machine I) (R : ℚ) (b : ℝ) :=
  ∀ᶠ i in s.U.f, ∀ X m, TestWord s.F (s.K i) R X m →
    (M.bench i).rank (M.V i X) ≤ b * (s.s i).unit m

variable {s : Station I} {M : Machine I} {R : ℚ} {b : ℝ}
    {D : Type} {a : Sheet M.N D} {m : I → Marker} {c : ℝ}

lemma Marked.tests (h : Marked s m a)
    (pos : 0 ≤ a.tag.width)
    (cap : ∀ j ∈ s.F, a.tag.width j < R)
    (zero : 0 ≤ R) :
    ∀ᶠ i in s.U.f, ∀ j,
      TestWord s.F (s.K i) R (word ((a.box i).term j)) (m i) := by
  have upper : ∀ᶠ i in s.U.f, ∀ j ∈ s.F, a.tag.year i j ≤ R :=
    (eventually_all_finset _).mpr fun j m =>
      ((tendsto_pi_nhds.mp h.approaches.tendsto j).eventually
        (gt_mem_nhds (cap j m))).mono fun _ h => h.le
  filter_upwards [h.badge, upper,h.term, h.approaches.current, h.approaches.le, h.allowed.valid, h.allowed.fits]
    with i badge b t c l v f j
  obtain ⟨_,w⟩ := t j
  have sub := a.box.subset_use i j
  refine ⟨⟨sub.trans v,f.mono sub,w.symm ▸ c,w.symm ▸ pos.trans l,?_⟩,badge.1 j,badge.2.1.1⟩
  intro k
  rw [Tokens.widthR,w]
  apply Rat.cast_le.mpr
  by_cases mem : k ∈ s.F
  · exact b k mem
  · rw [c k mem]
    exact zero

lemma Marked.small (h : Marked s m a)
    (mass : HasMass s m a.box c)
    (stock : Reserve s M R b)
    (pos : 0 ≤ a.tag.width)
    (cap : ∀ j ∈ s.F, a.tag.width j < R)
    (zero : 0 ≤ R)
    (bb : 0 ≤ b)
    {d : ℝ} (le : c < d) :
    M.SmallWire s.U a.box (b*d) := by
  have bound : ∀ᶠ i in s.U.f, weight M a.box i * s.unit m i ≤ d :=
    (Tendsto.eventually mass (gt_mem_nhds le)).mono fun _ h => h.le
  unfold Reserve at stock
  filter_upwards [h.tests pos cap zero, h.term, stock, bound] with i t u z cost
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost bb)
  unfold weight
  rw [Machine.value, Machine.wire, rank_bipro, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Machine.base, Atom.val, Bench.rank_tensor]
  rw [← (u j).1,mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (z _ _ (t j)) (Bench.rank_nonneg ..)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
