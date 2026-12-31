module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tandem
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsDraft
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Split
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Calibrating Swarm mass against length

We need the converse to `Sack.Sailed.rank_limit`: from convergence of
the total rank get convergence of the mass. Use the same method as
there; a fixed-tolerance estimate is enough to bound mass (intrinsic
price of visible words bounded away from zero). Then forward + uniqueness.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Calories

open PIT Supply Filter
open scoped Topology

variable {I : Type} {M : Machine I} {p : Lamps M} {s : Station I}
  {vol : Qty → ℝ} {raw : (Col → ℝ) → ℝ}

lemma of_positive
    (h : Positive s.U s.K s.F s.s M.book (fun i => (p i).cost) raw)
    (pad : s.pad = 0) {b : ℝ} (pos : 0 < b)
    (scale : Tendsto (fun i => (p i).eye.scale) s.U.f (𝓝 b))
    (live : ∀ x, s.F.White x → 0 < vol x)
    (normal : ∀ x, s.F.White x → vol x = b * raw (fun k => ↑(x k))) :
    Calories s p vol where
  pad := pad
  scale := ⟨_, pos, scale⟩
  pos := live _
  iff := by
    intro x a m c shoal white valid
    obtain ⟨y, near, t⟩ := shoal.width
    have e : (fun i => len _ (glow p a i)) =
        (fun i => (p i).eye.scale * (M.bench i).rank (M.wire i (a i))) :=
      funext fun i => (p i).eye.len_eval _
    have yconv : Tendsto (fun i => yearReal (y i)) s.U.f (𝓝 (yearReal x)) :=
      tendsto_pi_nhds.mpr fun k =>
        (Rat.continuous_coe_real.tendsto _).comp
          (tendsto_pi_nhds.mp (near.to_approach pad).tendsto k)
    have forward (d : ℝ) (wa : Tendsto (m.mass s) s.U.f (𝓝 d)) :
        Tendsto (fun i => len _ (glow p a i)) s.U.f (𝓝 (d * vol x)) := by
      let w : Sack M := ⟨a,y,m⟩
      have sail : w.Sailed s x d := {
        near := near
        allowed := shoal.allowed
        spare := shoal.spare
        term := (t.and valid).mono fun _ a j => ⟨(a.1 j).1,(a.1 j).2,a.2 j⟩
        converges := wa }
      rw [e, normal x white, mul_left_comm d b]
      exact scale.mul (sail.rank_limit white.nonneg yconv h)
    refine ⟨forward c, ?_⟩
    intro lenConv
    have rankConv : Tendsto (fun i => (M.bench i).rank (M.wire i (a i))) s.U.f (𝓝 (c * vol x / b)) := by
      rw [e] at lenConv
      refine (lenConv.div scale pos.ne').congr' ?_
      filter_upwards [scale.eventually (lt_mem_nhds pos)] with i h
      exact mul_div_cancel_left₀ _ h.ne'
    suffices ∃ C, ∀ᶠ i in s.U.f, m.mass s i ≤ C by
      have tc := tendsto_bounded this (.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (Bench.rank_nonneg ..) (Scale.unit_pos ..).le)
      rwa [mul_right_cancel₀ (live x white).ne'
        (tendsto_nhds_unique lenConv (forward _ tc))]
    have pr : 0 < raw (yearReal x) :=
      pos_of_mul_pos_right (by rw [← normal x white]; exact live x white) pos.le
    obtain ⟨δ,D,E⟩ := exists_between pr
    have high := ((h.continuous.tendsto _).comp yconv).eventually (le_mem_nhds E)
    obtain ⟨C,c⟩ := bounded_above rankConv
    refine ⟨C / (δ / 2), ?_⟩
    obtain ⟨R,lo⟩ := near.bounded
    obtain ⟨_,_,_,check⟩ := h.checks R (δ/2) 1 (half_pos D) zero_lt_one
    filter_upwards [c, check, high, t, near.current, near.le, lo, shoal.allowed.valid,
      shoal.allowed.fits, valid] with i ci check hi ti sup le bd good fits v
    apply (le_div_iff₀ (half_pos D)).mpr
    refine le_trans ?_ ci
    rw [Stamping.mass, Finset.sum_mul, Machine.wire, rank_bipro]
    apply Finset.sum_le_sum
    intro j _
    rw [Machine.base, Atom.val, Bench.rank_tensor, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Bench.rank_nonneg ..)
    let w := word ((a i).term j)
    have sub := a.subset_use i j
    have test : TestWord s.F (s.K i) R w (m i j) := by
      refine ⟨⟨sub.trans good, fits.mono sub, ?_, ?_, ?_⟩,(v j).1,(v j).2.1⟩
      · rw [(ti j).2]; exact sup
      · rw [(ti j).2]; exact white.nonneg.trans le
      · intro k; rw [Tokens.widthR,(ti j).2]; exact Rat.cast_le.mpr (bd k)
    rw [mul_comm, ← le_div_iff₀ (Scale.unit_pos ..), ← (ti j).1]
    have hδ := (abs_le.mp (check.rank test)).1
    change δ ≤ raw (yearReal (y i)) at hi
    rw [← (ti j).2] at hi
    change δ ≤ raw w.widthR at hi
    change δ / 2 ≤ (p i).cost.rank ((M.book i).v w) / _
    linarith only [hi,hδ]

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Calories
