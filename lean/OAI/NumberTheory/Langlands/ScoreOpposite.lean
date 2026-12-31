module

public import OAI.NumberTheory.Langlands.ScoreRealize
public import OAI.NumberTheory.Langlands.Score2.ScoreBT
public import OAI.NumberTheory.Langlands.ConeDefs
import OAI.Combinatorics.Langlands.ChainComplement
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Opposite scores by chain complements
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

open _root_.Filter Set MeasureTheory Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

def Score.Reflected (F G : Score L) : Prop :=
  ∀ t, IsCompl (F.gt (-t)) (G.ge t)

open scoped RankMetric in
theorem Score.exists_reflected [ComplementedLattice L] (F : Score L) :
    ∃ G, F.Reflected G := by
  obtain ⟨g,hg,h⟩ := exists_antitone_complements
    (f := fun t => F.gt (-t)) (fun _ _ h => F.gt_antitone (neg_le_neg h))
  let := Ranked.metricSpace L
  have lim {l : Filter ℝ} [l.NeBot] {x y : L}
      (hx : Tendsto (fun t => F.gt (-t)) l (𝓝 x)) (hy : Tendsto g l (𝓝 y)) : IsCompl x y :=
    ⟨disjoint_iff.mpr (tendsto_nhds_unique (hx.inf_nhds hy) (tendsto_const_nhds.congr
      (fun t => (h t).inf_eq_bot.symm))),
    codisjoint_iff.mpr (tendsto_nhds_unique (hx.sup_nhds hy) (tendsto_const_nhds.congr
      (fun t => (h t).sup_eq_top.symm)))⟩
  have hs : (⨆ t, g t) = ⊤ := by
    simpa using (lim (F.tendsto_gt_atTop.comp tendsto_neg_atBot_atTop)
      (tendsto_atBot_iSup hg)).sup_eq_top
  have hi : (⨅ t, g t) = ⊥ := by
    simpa using (lim (F.tendsto_gt_atBot.comp tendsto_neg_atTop_atBot)
      (tendsto_atTop_iInf hg)).inf_eq_bot
  refine ⟨ofAntitone g hg hs hi, fun t => lim ((F.tendsto_gt_right _).comp ?_)
    (tendsto_nhdsLT_iInf hg t)⟩
  exact continuous_neg.continuousWithinAt.tendsto_nhdsWithin (fun _ h => neg_lt_neg (mem_Iio.mp h))

theorem Score.Reflected.ae {F G : Score L} (h : F.Reflected G)
    {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {D : Grid Ω L} {f g : Ω → ℝ}
    (hf : D.Realizes F f) (hg : D.Realizes G g) :
    ∀ᵐ w ∂D.law, g w = -f w := by
  have e (t : ℝ) : ∀ᵐ w ∂D.law, t ≤ g w ↔ t ≤ -f w := by
    have a := hf.event_gt (-t)
    have b := hg.event_ge t
    have i := (D.cut_le_cut_iff (a.inter b) .empty).mp (by
      rw [D.cut_inter a b, hf.cut_gt, hg.cut_ge, (h t).inf_eq_bot]
      exact bot_le)
    have s := (D.cut_le_cut_iff .univ (a.union b)).mp (by
      rw [D.cut_union a b, hf.cut_gt, hg.cut_ge, (h t).sup_eq_top]
      exact le_top)
    filter_upwards [i, s] with w hi hs
    rw [show t ≤ -f w ↔ f w ≤ -t by constructor <;> intro <;> linarith]
    refine ⟨fun hw => le_of_not_gt (fun n => hi ⟨n, hw⟩), fun hw => ?_⟩
    exact (hs (mem_univ w)).resolve_left hw.not_gt
  filter_upwards [ae_all_iff.mpr (fun t : ℚ => e t)] with w hw
  rcases lt_trichotomy (g w) (-f w) with h | h | h
  · obtain ⟨t,hg,hf⟩ := exists_rat_btwn h
    exact (hg.not_ge ((hw t).mpr hf.le)).elim
  · exact h
  · obtain ⟨t,hf,hg⟩ := exists_rat_btwn h
    exact (hf.not_ge ((hw t).mp hg.le)).elim

variable {F G : Score L}

theorem Score.Reflected.l2 (h : F.Reflected G) (hf : F.L2) : G.L2 := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  refine rg.l2_iff.mpr ((rf.l2_iff.mp hf).congr ?_)
  filter_upwards [h.ae rf rg] with w e
  simp [e]

theorem Score.Reflected.inRange (h : F.Reflected G) {a b : ℝ} (hf : F.InRange a b) :
    G.InRange (-b) (-a) := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  refine (rg.inRange_iff _ _).mpr ?_
  filter_upwards [h.ae rf rg, (rf.inRange_iff _ _).mp hf] with w e hw
  rw [e]
  exact ⟨neg_le_neg hw.2, neg_le_neg hw.1⟩

theorem Score.Reflected.add_eq (h : F.Reflected G) : F + G = 0 := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  refine ((rf.add rg).eq_iff (F.pairGrid G).realizes_zero).mpr ?_
  filter_upwards [h.ae rf rg] with w e
  simp [e]

theorem Score2.shift_origin (t : ℝ) : shift (0 : Score2 L) t = constant t := by
  rw [shift_eq]
  exact toScore_injective (by simp [Score.addConst_eq_add])

variable {F G : Score2 L}

theorem Score.Reflected.gap_eq (h : F.toScore.Reflected G.toScore) (t : ℝ) :
    gap (shift 0 (-t)) G = gap F (shift 0 t) := by
  rw [Score2.shift_origin, Score2.shift_origin, Langlands.gap_eq, Langlands.gap_eq, sub_eq_sub_iff_add_eq_add]
  have plus (x y : Score2 L) : rk (x + y) = rk x + rk y :=
    Score.mean_add x.l2.l1 y.l2.l1
  rw [← plus, ← plus]
  apply congrArg rk
  apply Score2.toScore_injective
  let d := F.pairGrid G.toScore
  have rf := F.realizes_fst G.toScore
  have rg := F.realizes_snd G.toScore
  have c := d.realizes_constant
  refine ((((c (-t)).sup rg).add (c t)).eq_iff ((rf.sup (c t)).add rg)).mpr ?_
  filter_upwards [h.ae rf rg] with w e
  rw [← max_add_add_right, ← max_add_add_right, e]
  simp [add_comm]

theorem Score2.exists_opposite [ComplementedLattice L] (F : Score2 L) :
    ∃ G : Score2 L, ConeOpposite F G ∧ (IsScalarBound 0 F → IsScalarBound 0 G) ∧
      ∀ t, gap (shift 0 (-t)) G = gap F (shift 0 t) := by
  obtain ⟨g, h⟩ := F.exists_reflected
  let G : Score2 L := ⟨g, h.l2 F.l2⟩
  refine ⟨G, ?_, ?_, h.gap_eq⟩
  · rw [ConeOpposite, coneAdd_eq]
    exact toScore_injective h.add_eq
  · simp only [IsScalarBound, shift_origin]
    rintro ⟨t,ht⟩
    exact ⟨t, show g.InRange (-t) t by simpa using h.inRange (a := -t) (b := t) ht⟩

end OAI.NumberTheory.Langlands
