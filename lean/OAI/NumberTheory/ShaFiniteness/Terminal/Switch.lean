module

public import OAI.NumberTheory.ShaFiniteness.Terminal.Interpolate
public import OAI.NumberTheory.ShaFiniteness.Tensor.Tree

/-!
# Switching inequality at a blended price
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Terminal
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u

variable [FlagTheory.{u}]
variable {n k : ℕ} {L M : Type u} [RankLat L] [RankLat M] {m : Meter (F L)}
variable {moves : Moves n k} {d : ℝ} {S H : F L}

open Filter Topology

namespace Schedule

variable (s : Schedule m moves S)

def gain (H : F L) : ℝ := pair H (s.T (Fin.last n)) - pair H (s.T 0)

/-- Bound with radius rounded up to 3. -/
theorem won_bound {f : Family m moves} {v : ℝ} {nearby : F L}
    (invariant : Invariant m moves H) (approx : dist nearby H ≤ 1)
    (win : f.Won S nearby v) :
    v ≤ s.gain H + n * k * (6 * tail) + 3 * √n := by
  have lim := (((f.pair_limit H (s.T (Fin.last n))).sub (f.pair_limit H (s.T 0))).add_const
    (f.d * (n * k * (6 * tail)))).add_const (f.d * (3 * √n))
  rw [← mul_sub, ← mul_add, ← mul_add] at lim
  apply le_of_mul_le_mul_left _ f.pos
  apply ge_of_tendsto lim
  filter_upwards [win _ (Real.sqrt_pos.mpr f.pos)] with q h

  have close := ((f.proj q).dist_le nearby H).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) approx)
  have a := s.carries_bound invariant (r := 3 * √f.d) (h.change (by linarith) le_rfl)
  rw [mul_assoc 3 (√f.d) (√f.d), Real.mul_self_sqrt f.pos.le] at a
  linarith only [a]

variable {α : Type*}

/-- Detection bound from witnesses at good leaves and tree approximation of H.
Bad leaves only need symmetry and signal orthogonality (for convenience we
ask for this for all labels). -/
theorem switching (leaf : α → F L) (good : α → Prop) [DecidablePred good]
    (leaf_invariant : ∀ a, Invariant m moves (leaf a)) (orthog : ∀ a, pair (leaf a) S = 0)
    (invariant : Invariant m moves H)
    (tree : Blend α) (approx : dist (tree.eval leaf) H ≤ 1)
    (many : 9 / 10 ≤ tree.avg (fun a => if good a then 1 else 0))
    {v : ℝ} (hv : 0 < v) (avail : Winnable m moves S leaf good v) :
    0.8 * v ≤ s.gain H + n * k * (6 * tail) + 3 * √n := by
  let indicator a := if good a then (1 : ℝ) else 0
  have key (t : Blend α) : ∃ req : Finset α, ∀ f : Family m moves,
      (∀ a ∈ req, good a → ∀ᶠ q in cofinite, (f.proj q).Won S (leaf a) v) →
        f.Won S (t.eval leaf) ((2 * t.avg indicator - 1) * v) := by
    induction t with

    | leaf a =>
      refine ⟨{a}, fun f h => Family.won_of_eventually ?_⟩
      by_cases ha : good a
      · norm_num [Blend.avg, indicator, ha]
        exact h a (by simp) ha
      · exact .of_forall fun q => (f.proj q).fallback f.pos (leaf_invariant a) (orthog a)
          (by simpa [Blend.avg, indicator, ha] using hv)
    | fork l r u hl hr =>
      obtain ⟨A,hA⟩ := hl
      obtain ⟨B,hB⟩ := hr
      classical
      refine ⟨A ∪ B, fun f h => ?_⟩
      rw [Blend.avg, Blend.eval]
      convert (hA f (fun a ha => h a (Finset.mem_union_left _ ha))).interpolate
        (hB f (fun a ha => h a (Finset.mem_union_right _ ha))) u using 1
      ring
  obtain ⟨req,hr⟩ := key tree
  obtain ⟨f,hf⟩ := avail req
  apply le_trans _ (s.won_bound invariant approx (hr f hf))
  change 9 / 10 ≤ tree.avg indicator at many
  exact mul_le_mul_of_nonneg_right (by linarith) hv.le

end Schedule
end Terminal
end OAI.NumberTheory.ShaFiniteness
