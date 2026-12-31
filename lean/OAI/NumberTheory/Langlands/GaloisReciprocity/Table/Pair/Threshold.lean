module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pair
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Extremal optimizers are horizontal

Approach a slope from above to get the least optimizer or below to
get the greatest. This also gives a closed-induction principle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Pair

variable {L W : Type} [CompleteLattice L] [Ranked L] [CompleteLattice W] [Ranked W]

variable (p : Pair L W) (x : L) (s : ℝ)

/-- Least optimizer (under optimality). -/
def small : L := sInf {y | p.Wins x s y}

/-- Greatest optimizer (under optimality). -/
def big : L := sSup {y | p.Wins x s y}

variable {p x s} {y : L}

lemma Wins.small_le (h : p.Wins x s y) : p.small x s ≤ y := sInf_le h
lemma Wins.le_big (h : p.Wins x s y) : y ≤ p.big x s := le_sSup h

section

variable [MetricSpace L] [RankMetric L]

open Filter _root_.Topology
open scoped RankMetric

private lemma limit {u : ℕ → ℝ} {v : ℕ → L}
    (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 y))
    (hf : ∀ n, p.Flat (v n)) (hw : ∀ n, p.Wins x (u n) (v n)) :
    p.Flat y ∧ p.Wins x s y := by
  let := Ranked.metricSpace W
  constructor
  · exact (isClosed_eq p.loHom.continuous p.hiHom.continuous).mem_of_tendsto hv
      (Eventually.of_forall hf)
  · intro z
    have left : Tendsto (fun n => p.gain x (u n) z) atTop (𝓝 (p.gain x s z)) :=
      tendsto_const_nhds.sub (hu.mul tendsto_const_nhds)
    have right : Tendsto (fun n => p.gain x (u n) (v n)) atTop (𝓝 (p.gain x s y)) :=
      ((continuous_rk.tendsto _).comp (tendsto_const_nhds.inf_nhds
        ((p.hiHom.continuous.tendsto _).comp hv))).sub
        (hu.mul ((continuous_rk.tendsto _).comp hv))
    exact le_of_tendsto_of_tendsto' left right (fun n => hw n z)

variable [RankCC L]

lemma Optimal.small_induct (h : p.Optimal) {b : ℝ} (hb : s < b)
    (P : L → Prop) (hc : IsClosed {y | P y})
    (hall : ∀ t ∈ Set.Ioo s b, ∀ y, p.Wins x t y → P y) :
    (p.Flat (p.small x s) ∧ p.Wins x s (p.small x s)) ∧ P (p.small x s) := by
  obtain ⟨u, ha, hm, hu⟩ := exists_seq_strictAnti_tendsto' hb
  choose v hf hw using fun n => h x (u n)
  have hv : Monotone v := monotone_nat_of_le_succ fun n =>
    (hw (n + 1)).cross (hw n) (ha (Nat.lt_succ_self n))
  have hlim := limit hu (tendsto_atTop_iSup hv) hf hw
  have he : p.small x s = ⨆ n, v n := le_antisymm hlim.2.small_le
    (iSup_le fun n => le_sInf fun _ hz => Wins.cross hz (hw n) (hm n).1)
  rw [he]
  exact ⟨hlim, hc.mem_of_tendsto (tendsto_atTop_iSup hv)
    (Eventually.of_forall fun n => hall _ (hm n) _ (hw n))⟩

lemma Optimal.big_induct (h : p.Optimal) {b : ℝ} (hb : b < s)
    (P : L → Prop) (hc : IsClosed {y | P y})
    (hall : ∀ t ∈ Set.Ioo b s, ∀ y, p.Wins x t y → P y) :
    (p.Flat (p.big x s) ∧ p.Wins x s (p.big x s)) ∧ P (p.big x s) := by
  obtain ⟨u, ha, hm, hu⟩ := exists_seq_strictMono_tendsto' hb
  choose v hf hw using fun n => h x (u n)
  have hv : Antitone v := antitone_nat_of_succ_le fun n =>
    (hw n).cross (hw (n + 1)) (ha (Nat.lt_succ_self n))
  have hlim := limit hu (tendsto_atTop_iInf hv) hf hw
  have he : (⨅ n, v n) = p.big x s := le_antisymm hlim.2.le_big
    (le_iInf fun n => sSup_le fun _ hz => (hw n).cross hz (hm n).2)
  rw [← he]
  exact ⟨hlim, hc.mem_of_tendsto (tendsto_atTop_iInf hv)
    (Eventually.of_forall fun n => hall _ (hm n) _ (hw n))⟩

end

section
variable [RankCC L]

lemma Optimal.small (h : p.Optimal) (x s) :
    p.Flat (p.small x s) ∧ p.Wins x s (p.small x s) := by
  let := Ranked.metricSpace L
  obtain ⟨b, hb⟩ := exists_gt s
  exact (h.small_induct hb (fun _ => True) isClosed_univ (by intros; trivial)).1

lemma Optimal.big (h : p.Optimal) (x s) :
    p.Flat (p.big x s) ∧ p.Wins x s (p.big x s) := by
  let := Ranked.metricSpace L
  obtain ⟨b, hb⟩ := exists_lt s
  exact (h.big_induct hb (fun _ => True) isClosed_univ (by intros; trivial)).1

end

/-- Least high hull of a low cut. -/
def hull (p : Pair L W) (x : L) := p.small x 0

/-- Greatest high subcut of a low cut. -/
def core (p : Pair L W) (x : L) := p.big x 1

namespace Optimal

variable [RankCC L] (h : p.Optimal)
include h

lemma hull_flat (x) : p.Flat (p.hull x) := (h.small x 0).1
lemma core_flat (x) : p.Flat (p.core x) := (h.big x 1).1

lemma hull_contains (x) : p.lo x ≤ p.hi (p.hull x) :=
  wins_zero.mp (h.small x 0).2
lemma core_inside (x) : p.hi (p.core x) ≤ p.lo x :=
  wins_one.mp (h.big x 1).2

lemma hull_le : p.hull x ≤ y ↔ p.lo x ≤ p.hi y :=
  ⟨fun k => (h.hull_contains x).trans (p.hi_mono k), fun k => (wins_zero.mpr k).small_le⟩
lemma le_core : y ≤ p.core x ↔ p.hi y ≤ p.lo x :=
  ⟨fun k => (p.hi_mono k).trans (h.core_inside x), fun k => (wins_one.mpr k).le_big⟩

lemma le_hull (x) : x ≤ p.hull x := by rw [← p.lo_le, h.hull_flat]; exact h.hull_contains x
lemma core_le (x) : p.core x ≤ x := by rw [← p.lo_le, h.core_flat]; exact h.core_inside x

lemma hull_le_flat (k : p.Flat y) : p.hull x ≤ y ↔ x ≤ y := by rw [h.hull_le, ← k, p.lo_le]
lemma flat_le_core (k : p.Flat y) : y ≤ p.core x ↔ y ≤ x := by rw [h.le_core, ← k, p.lo_le]

lemma hull_sup (x y) : p.hull (x ⊔ y) = p.hull x ⊔ p.hull y := by
  apply eq_of_forall_ge_iff
  intro z
  rw [sup_le_iff, h.hull_le, h.hull_le, h.hull_le, map_sup, sup_le_iff]

lemma hull_mono : Monotone p.hull :=
  fun _ y k => (h.hull_le_flat (h.hull_flat y)).mpr (k.trans (h.le_hull y))

end Optimal
end Pair

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
