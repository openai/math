module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.Langlands.Supermodular.Penalty
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Stability.Supports.Triangles

/-!
# Sharp rank stability

Standalone lemma `packet-A3-stability` from Paper 8.

Equivalent wording without a named auxiliary group. Use
invariance in Hypothesis 2 under all compatible lattice symmetries
(as defined below). This is enough since such invariants are in
particular invariant for the manuscript's group. Conversely one could
take the group of all such pairs of symmetries.

Use the greatest optimizer and envelope area proof from the
manuscript; discrete integration by parts (see `Supports.Triangles`).
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Stability

variable {L N : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice N] [BoundedOrder N] [Ranked N]

/-- Invariant under the group of all compatible pairs of symmetries. -/
def Invariant (W : L → N) (Y : N) (i : L) : Prop :=
  ∀ (e : L ≃o L) (f : N ≃o N),
    (∀ v, rk (e v) = rk v) → (∀ u, rk (f u) = rk u) →
    (∀ v, W (e v) = f (W v)) → f Y = Y → e i = i

def measured (W : L → N) (Y : N) (v : L) := rk (W v ⊓ Y)

structure Trial (W : L → N) (X X' : L) (Y : N) (ε δ : ℝ) : Prop where
  zeroL : rk (⊥ : L) = 0
  zeroN : rk (⊥ : N) = 0
  oneL : rk (⊤ : L) = 1
  oneN : rk (⊤ : N) = 1
  join (u v) : W (u ⊔ v) = W u ⊔ W v
  meet (u v) : W (u ⊓ v) = W u ⊓ W v
  rank (v) : rk (W v) = rk v
  total : X ⊔ X' = ⊤
  disj : X ⊓ X' = ⊥
  weight : rk Y = rk X
  split : (W X ⊓ Y) ⊔ (W X' ⊓ Y) = Y
  invariant (i) : Invariant W Y i →
    (i ⊓ X) ⊔ (i ⊓ X') = i ∧ measured W Y i ≤ rk (i ⊓ X) + ε
  moment : measured W Y X ≤ rk X ^ 2 + δ

variable {W : L → N} {X X' : L} {Y : N} {ε δ : ℝ}

namespace Trial

variable (h : Trial W X X' Y ε δ)

local notation "m" => measured W Y
private def f (W : L → N) (Y : N) (t : ℝ) (u : L) :=
  measured W Y u - t * rk u
local notation "F" => f W Y

include h

private theorem bot : W ⊥ = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by rw [h.rank,h.zeroL,h.zeroN])).symm

private theorem top : W ⊤ = ⊤ :=
  eq_of_le_of_rk_ge le_top (by rw [h.rank,h.oneL,h.oneN])

private theorem rangeL (u : L) : 0 ≤ rk u ∧ rk u ≤ 1 :=
  ⟨h.zeroL ▸ rk_mono bot_le, h.oneL ▸ rk_mono le_top⟩

private theorem bot_f (t) : F t ⊥ = 0 := by
  simp [f,measured,h.bot,h.zeroL,h.zeroN]

private theorem top_f (t) : F t ⊤ = rk X - t := by
  simp [f,measured,h.top,h.weight,h.oneL]

private theorem bounds (u) : m u ≤ rk X ∧ m u ≤ rk u := by
  unfold measured
  rw [← h.weight, ← h.rank u]
  exact ⟨rk_mono inf_le_right, rk_mono inf_le_left⟩

private theorem mono : Monotone m := by
  intro u v huv
  apply rk_mono
  apply inf_le_inf _ le_rfl
  rw [← inf_eq_left, ← h.meet, inf_eq_left.mpr huv]

private theorem super (t : ℝ) : Supermodular (F t) := by
  intro u v
  have mm : m u + m v ≤ m (u ⊔ v) + m (u ⊓ v) := by
    unfold measured
    rw [h.join,h.meet, ← rk_sup_add_rk_inf, inf_inf_inf_comm, inf_idem]
    exact add_le_add (rk_mono (sup_le (inf_le_inf le_sup_left le_rfl)
      (inf_le_inf le_sup_right le_rfl))) le_rfl
  unfold f
  linarith only [mm, congrArg (t * ·) (rk_sup_add_rk_inf u v)]

private theorem whole (t : ℝ) : F t X + F t X' = F t ⊤ := by
  have step := rk_sup_add_rk_inf (W X ⊓ Y) (W X' ⊓ Y)
  rw [h.split, inf_inf_inf_comm, ← h.meet, h.disj, h.bot, bot_inf_eq, h.zeroN] at step
  have add := rk_sup_add_rk_inf X X'
  rw [h.total,h.disj,h.zeroL] at add
  unfold f measured
  rw [h.top, top_inf_eq]
  linarith only [step, congrArg (t * ·) add]

private theorem pair (t : ℝ) {u v : L} (hu : u ≤ X) (hv : v ≤ X') :
    F t (u ⊔ v) = F t u + F t v := by
  have uv : u ⊓ v = ⊥ := le_bot_iff.mp ((inf_le_inf hu hv).trans h.disj.le)
  have vx : v ⊓ X = ⊥ := by
    rw [inf_comm]
    exact le_bot_iff.mp ((inf_le_inf le_rfl hv).trans h.disj.le)
  -- The supermodular excess increases up to the whole pair, where it vanishes.
  have a := h.super t u v
  rw [uv,h.bot_f] at a
  have b := h.super t (u ⊔ v) X
  rw [sup_inf_assoc_of_le v hu,vx,sup_bot_eq, sup_comm (u ⊔ v),
    ← sup_assoc, sup_eq_left.mpr hu] at b
  have c := h.super t (X ⊔ v) X'
  rw [sup_assoc,sup_eq_right.mpr hv,h.total,sup_comm X v,sup_inf_assoc_of_le X hv,
    h.disj,sup_bot_eq,sup_comm v X] at c
  linarith only [a,b,c,h.whole t]

private theorem optimize [RankCC L] (t : ℝ) :
    ∃ i, Invariant W Y i ∧ ∀ u, F t u ≤ F t i := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace N
  have iso : Isometry W := by
    apply Isometry.of_dist_eq
    intro u v
    simp only [dist_eq_rdist, rdist_eq, ← h.join, ← h.meet, h.rank]
  have cm : Continuous m :=
    continuous_rk.comp (lipschitz_rk_inf.continuous.comp
      (iso.continuous.prodMk (continuous_const (y := Y))))
  let f : L → EReal := fun u => F t u
  have sm : Supermodular f := by
    intro u v
    simp only [f,← EReal.coe_add]
    exact EReal.coe_le_coe (h.super t u v)
  have cf : Continuous (F t) :=
    cm.sub (continuous_const.mul continuous_rk)
  have continuous : Continuous f := continuous_coe_real_ereal.comp cf
  have bound : ∃ C : ℝ, ∀ u, f u ≤ C := by
    refine ⟨1 + |t|, fun u => EReal.coe_le_coe ?_⟩
    have k := (h.bounds u).2.trans (h.rangeL u).2
    have l := mul_le_mul (neg_le_abs t) (h.rangeL u).2 (h.rangeL u).1 (abs_nonneg t)
    change m u - t * rk u ≤ _
    linarith only [k,l]
  obtain ⟨i,hi,best⟩ := (sm.opt continuous.upperSemicontinuous bound).1
  change f i = _ at hi
  refine ⟨i,?_,?_⟩
  · intro e g rr rr' compat fix
    have mm (v) : m (e v) = m v := by
      calc
        _ = rk (g (W v) ⊓ g Y) := by rw [fix, ← compat]; rfl
        _ = _ := by rw [← g.map_inf, rr']; rfl
    have eq : F t (e i) = F t i := by unfold Trial.f; rw [rr,mm]
    have le : e i ≤ i := best ((congrArg Real.toEReal eq).trans hi)
    exact eq_of_le_of_rk_ge le (rr i).ge
  · intro u
    have fu : f u ≤ f i := hi.symm ▸ le_iSup f u
    simpa [f] using fu

private theorem part (t : ℝ) {i} (sym : Invariant W Y i)
    (maxim : ∀ u, F t u ≤ F t i)
    {v : L} (le : v ≤ X) :
    F t v ≤ F t (i ⊓ X) := by
  have at_i := h.pair t (inf_le_right (a := i)) (inf_le_right (a := i))
  rw [(h.invariant _ sym).1] at at_i
  have ub := maxim (v ⊔ (i ⊓ X'))
  rw [h.pair t le inf_le_right, at_i] at ub
  exact le_of_add_le_add_right ub

/-- Sharp rank stability. `complete` asks completeness for the rank metric. -/
theorem stability
    (complete : letI := Ranked.metricSpace L; CompleteSpace L)
    (v : L) :
    0 ≤ ε + δ ∧
    measured W Y v - rk X * rk v ≤ Real.sqrt ((ε+δ) * rk v * (1-rk v)) := by
  have : RankCC L := by
    let := Ranked.metricSpace L
    have : CompleteSpace L := complete
    exact RankMetric.rankCC_of_completeSpace L
  choose i sym maxim using h.optimize
  let j := fun t => i t ⊓ X
  have supports : Supports (fun t => F t (i t)) (fun t => F t (j t))
      (fun t => rk (i t)) (fun t => rk (j t)) ε := by
    refine ⟨fun s t => ?_,fun s t => ?_,fun s => ?_⟩
    · refine le_trans ?_ (maxim t (i s))
      unfold f
      exact le_of_eq (by ring)
    · refine le_trans ?_ (h.part t (sym t) (maxim t) (show j s ≤ X from inf_le_right))
      unfold f
      exact le_of_eq (by ring)
    · simpa [f] using (h.invariant _ (sym s)).2
  refine supports.triangles ?_ ?_ (fun t => maxim t v) ?_ ?_
    (h.rangeL X).1 (h.rangeL X).2 (h.rangeL v).1 (h.rangeL v).2
    (h.bounds v).1 (h.bounds v).2
  · intro t; simpa only [h.bot_f] using maxim t ⊥
  · intro t; simpa only [h.top_f] using maxim t ⊤
  · simpa [f] using (h.mono (show j 0 ≤ X from inf_le_right)).trans h.moment
  · refine le_trans ?_ (h.part 1 (sym _) (maxim _) bot_le)
    rw [h.bot_f]
    exact sub_nonpos.mpr (by rw [one_mul]; exact (h.bounds _).2)

end Trial

end OAI.NumberTheory.Langlands.GaloisReciprocity.Stability
