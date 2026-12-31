module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Basin
import OAI.NumberTheory.Langlands.RankedScoreGrid
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Feeding in a static score

The diagonal bound's equality can be propagated past score additions
with one static operand.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {a B : ℝ}

structure Motion (a : ℝ) where
  age : ℝ → ℝ
  mono : Monotone age
  range : ∀ t, age t ∈ Set.Icc 0 a

namespace Motion

variable (m : Motion a)

theorem bound (x : Score2 L) :
    (x.map m.age m.mono).InRange 0 a := by
  have rx := x.realizes.map m.age m.mono
  constructor
  · exact ((x.grid.realizes_constant _).le_iff rx).mpr (.of_forall fun _ => (m.range _).1)
  · exact (rx.le_iff (x.grid.realizes_constant _)).mpr (.of_forall fun _ => (m.range _).2)

/-- Reindexing carrier score by age paid. -/
def run (x : Score2 L) : Score2 L :=
  ⟨x.map m.age m.mono, Score.Bounded.l2 ⟨_, _, m.bound x⟩⟩

theorem ages (x : Score2 L) : m.run x ∈ Ages L a :=
  m.bound x

def shift (t : ℝ) : Motion a where
  age s := m.age (s + t)
  mono _ _ h := m.mono (add_le_add h le_rfl)
  range _ := m.range _

def jump (ha : 0 ≤ a) (t : ℝ) : Motion a where
  age s := if t ≤ s then a else 0
  mono x y h := by
    dsimp only
    split
    · exact (ite_eq_left (le_trans ‹_› h)).symm.le
    · split
      · exact ha
      · exact le_rfl
  range _ := by
    split
    · exact ⟨ha, le_rfl⟩
    · exact ⟨le_rfl, ha⟩

end Motion

namespace Basin

variable {D : Score2 L → ℝ}

open MeasureTheory Filter Topology

private def peak {α : Type*} [SemilatticeSup α] (u : ℕ → α) : ℕ → α
  | 0 => u 0
  | n+1 => peak u n ⊔ u (n+1)

/-- Envelope of countably many bounded functions on a grid. -/
private theorem envelope {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω L}
    (hD : Basin D a B) {x : Score2 L} {f : Ω → ℝ}
    (hx : x ∈ Ages L a) (rx : G.Realizes x f) (fa : ∀ ω, f ω ≤ a)
    (u : ℕ → Score2 L) (g : ℕ → Ω → ℝ) (hu : ∀ n, Full D a B (u n))
    (ru : ∀ n, G.Realizes (u n) (g n))
    (gf : ∀ n ω, g n ω ∈ Set.Icc 0 (f ω))
    (dense : ∀ ω t, t < f ω → ∃ n, t < g n ω) :
    Full D a B x := by
  have full (n) : Full D a B (peak u n) := by
    induction n with
    | zero => exact hu 0
    | succ n ih => exact (hD.lattice ih (hu (n+1))).2
  have rp (n) : G.Realizes (peak u n).toScore (peak g n) := by
    induction n with
    | zero => exact ru 0
    | succ n ih => exact ih.sup (ru (n+1))
  have pf (ω) (n) : peak g n ω ∈ Set.Icc 0 (f ω) := by
    induction n with
    | zero => exact gf 0 ω
    | succ n ih => exact ⟨le_sup_of_le_left ih.1, sup_le ih.2 (gf _ _).2⟩
  have under (n) : peak u n ≤ x :=
    ((rp n).le_iff rx).mpr (.of_forall fun ω => (pf ω n).2)
  have lp (ω) : Tendsto (fun n => peak g n ω) atTop (𝓝 (f ω)) := by
    apply tendsto_order.2
    refine ⟨?_, fun _ h => .of_forall fun n => (pf ω n).2.trans_lt h⟩
    intro t ht
    obtain ⟨n, hn⟩ := dense ω t ht
    refine (eventually_ge_atTop n).mono fun k hk => ?_
    induction k, hk using Nat.le_induction with
    | base =>
      cases n with
      | zero => exact hn
      | succ n => exact hn.trans_le le_sup_right
    | succ k _ ih => exact ih.trans_le le_sup_left
  apply hD.limit hx full under
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp_rw [Score2.dist_eq, fun n => (rp n).d2 rx]
  rw [← show Real.sqrt (∫ _ : Ω, (0:ℝ) ∂G.law) = 0 by simp]
  refine (tendsto_integral_of_dominated_convergence (fun _ => a^2)
    (fun n => (((rp n).meas.sub rx.meas).pow_const 2).aestronglyMeasurable)
    (integrable_const _) ?_ ?_).sqrt
  · intro n
    refine .of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [sq_le_sq, Pi.sub_apply, abs_of_nonpos (sub_nonpos.mpr (pf ω n).2),
      abs_of_nonneg hD.cap, neg_sub]
    exact (sub_le_self _ (pf ω n).1).trans (fa ω)
  · exact .of_forall fun ω => by simpa using ((lp ω).sub_const (f ω)).pow 2

/-- Feed a static score. If exact for all translates `m(x+c)` and for
all static-layer ages `a·1(y≥c)`, exact for `m(x+y)`. -/
theorem feed (hD : Basin D a B) {x y : Score2 L}
    {m : Motion a} (hc : Continuous m.age)
    (hx : ∀ t, Full D a B ((m.shift t).run x))
    (hy : ∀ t, Full D a B ((Motion.jump hD.cap t).run y)) :
    Full D a B (m.run (x + y)) := by
  have rx := x.realizes_fst y.toScore
  have ry := x.realizes_snd y.toScore
  have rz := (rx.add ry).map m.age m.mono
  obtain ⟨s, hs⟩ := exists_surjective_nat ℚ
  let u n := (m.shift (s n)).run x ⊓ (Motion.jump hD.cap (s n)).run y
  let g n (p : ℝ × ℝ) := min (m.age (p.1 + s n)) (if (s n:ℝ) ≤ p.2 then a else 0)
  refine envelope hD (m.ages _) rz (fun _ => (m.range _).2) u g ?_ ?_ ?_ ?_
  · exact fun _ => (hD.lattice (hx _) (hy _)).1
  · exact fun n => (rx.map _ (m.shift (s n)).mono).inf
      (ry.map _ (Motion.jump hD.cap (s n)).mono)
  · intro n p
    unfold g
    split
    · rw [min_eq_left (m.range _).2]
      exact ⟨(m.range _).1, m.mono (add_le_add le_rfl ‹_›)⟩
    · rw [min_eq_right (m.range _).1]
      exact ⟨le_rfl, (m.range _).1⟩
  · intro p t ht
    have mem : {r | t < m.age (p.1 + r)} ∈ 𝓝 p.2 :=
      (hc.comp (continuous_const.add continuous_id)).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds ht)
    obtain ⟨l, r, ⟨hl, hr⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp mem
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hl
    obtain ⟨n, rfl⟩ := hs q
    refine ⟨n, ?_⟩
    unfold g
    rw [ite_eq_left hq'.le, min_eq_left (m.range _).2]
    exact sub ⟨hq, hq'.trans hr⟩

end Basin

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
