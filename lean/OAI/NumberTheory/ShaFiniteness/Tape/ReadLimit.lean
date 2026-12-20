module

public import OAI.NumberTheory.ShaFiniteness.Tape.Defect

/-!
# Digit readout on admissible cuts

First on small cuts by all-width images, then extend using contraction in gap
(after normalization).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D} (t : Tape S)

/-- The digit fields of the tape are given by the low projections. -/
class Low : Prop where
  digit : t.digit = S.low
  digAct : t.digAct = S.lowAct

variable [t.Register] (q : Nat.Primes) (d : ℝ) {X Y : t.Cut} {f : D.R}

theorem len_sample_sat_small (h : t.Small X) :
    len (S.sample q d (t.sat X)) = max d 0 * len X := by
  rcases le_total 0 d with hd|hd
  · rw [t.len_sample_sat q hd,t.generic_sat' h,max_eq_left hd]
  · rw [S.zero_len_V hd,max_eq_right hd,zero_mul]

theorem gap_lowAct_sample (hf : f.Good D.n) (h : t.Small X) (k : t.Small Y) :
    gap ((S.lowAct q d f).map (S.sample q d (t.sat X))) (S.sample q d (t.sat Y)) ≤
      max d 0 * gap ((t.act f).map X) Y := by
  rw [gap_eq_sup,gap_eq_sup,mul_sub,← t.len_sample_sat_small q d (t.small_grade hf h k).2,
    ← t.len_sample_sat_small q d k]
  exact sub_le_sub_right (len_mono (sup_le (t.lowAct_sample_sat q d hf le_sup_left)
    (t.sample_sat_mono q d le_sup_right))) _

theorem sample_lip : LipschitzOnWith ⟨max d 0,le_max_right ..⟩
    (fun X => S.sample q d (t.sat X)) {X | t.Small X} := by
  refine .of_dist_le_mul fun _ h _ k => ?_
  rw [dist_eq_d1,dist_eq_d1]
  simpa only [S.lowAct_one,t.act_one,Stage.Obj.Hom.one_map,d1,mul_add] using!
    add_le_add (t.gap_lowAct_sample q d Op.good_one h k) (t.gap_lowAct_sample q d Op.good_one k h)

variable [t.Low]

theorem tendsto_sample (h : t.Adm X) :
    Tendsto (fun Y => S.sample q d (t.sat Y)) (𝓝[{Y | t.Small Y}] X) (𝓝 (t.read q d X)) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp h
  have hc : Cauchy (𝓝[{Y | t.Small Y}] X) :=
    cauchy_iff_exists_le_nhds.mpr ⟨X,nhdsWithin_le_nhds⟩
  rw [read,Low.digit]
  exact (hc.map_of_le (t.sample_lip q d).uniformContinuousOn inf_le_right).le_nhds_lim

theorem read_eq_sample (h : t.Small X) : t.read q d X = S.sample q d (t.sat X) := by
  rw [read,Low.digit]
  have := mem_closure_iff_nhdsWithin_neBot.mp h.adm
  exact ((t.sample_lip q d).continuousOn _ h).tendsto.limUnder_eq

/-- Approximation by small cuts and simultaneous digit convergence. -/
theorem read_seq (h : t.Adm X) :
    ∃ x : ℕ → t.Cut, (∀ n, t.Small (x n)) ∧ Tendsto x atTop (𝓝 X) ∧
      ∀ p a, Tendsto (fun n => S.sample p a (t.sat (x n))) atTop (𝓝 (t.read p a X)) := by
  obtain ⟨x,hx,l⟩ := mem_closure_iff_seq_limit.mp h
  exact ⟨x,hx,l,fun _ _ => (t.tendsto_sample _ _ h).comp
    (tendsto_nhdsWithin_iff.mpr ⟨l,.of_forall hx⟩)⟩

theorem neutral_read' (h : t.Adm X) : (S.V d).Neutral (t.read q d X) := by
  obtain ⟨x,_,_,l⟩ := t.read_seq h
  exact (S.neutral d).isClosed_neutral.mem_of_tendsto (l q d)
    (.of_forall fun _ => (t.neutral_sat _).sample q d)

theorem len_read_any (h : t.Adm X) : len (t.read q d X) = max d 0 * len X := by
  obtain ⟨x,hx,e,l⟩ := t.read_seq h
  exact tendsto_nhds_unique_of_eventuallyEq (l q d).len (e.len.const_mul _)
    (.of_forall fun n => t.len_sample_sat_small q d (hx n))

theorem gap_lowAct_read (hf : f.Good D.n) (h : t.Adm X) (k : t.Adm Y) :
    gap ((S.lowAct q d f).map (t.read q d X)) (t.read q d Y) ≤
      max d 0 * gap ((t.act f).map X) Y := by
  obtain ⟨x,hx,e,l⟩ := t.read_seq h
  obtain ⟨y,hy,g,m⟩ := t.read_seq k
  exact le_of_tendsto_of_tendsto'
    ((((S.lowAct q d f).continuous_map.tendsto _).comp (l q d)).gap (m q d))
    (((((t.act f).continuous_map.tendsto _).comp e).gap g).const_mul _)
    (fun n => t.gap_lowAct_sample q d hf (hx n) (hy n))

theorem lowAct_read (hf : f.Good D.n) (h : t.Adm X) (k : t.Adm Y)
    (l : (t.act f).map X ≤ Y) :
    (S.lowAct q d f).map (t.read q d X) ≤ t.read q d Y := by
  have e := t.gap_lowAct_read q d hf h k
  rw [gap_eq_zero.mpr l,mul_zero] at e
  exact gap_eq_zero.mp (e.antisymm (gap_nonneg ..))

theorem read_mono' (h : t.Adm X) (k : t.Adm Y) (l : X ≤ Y) :
    t.read q d X ≤ t.read q d Y := by
  simpa [S.lowAct_one] using t.lowAct_read q d Op.good_one h k (by simpa [t.act_one])

theorem low_read {a} (ha : a ≤ d) (h : t.Adm X) :
    (S.low q a d).map (t.read q d X) = t.read q a X := by
  obtain ⟨x,_,_,l⟩ := t.read_seq h
  exact tendsto_nhds_unique_of_eventuallyEq (((S.low q a d).continuous_map.tendsto _).comp
    (l q d)) (l q a) (.of_forall fun _ => S.low_sample q d ha _)

theorem low_sat_le_read (h : t.Small X) (w) :
    (S.low q d w).map (t.sat X w) ≤ t.read q d X := by
  rw [t.read_eq_sample q d h]
  exact S.low_le_sample ..

open scoped Proof

theorem read_cheap' (h : t.Cheap X) : t.read q d X = t.sat X d := by
  rcases le_total 0 d with hd|hd
  · rw [t.read_eq_sample q d h.small]
    refine (eq_of_len_eq (S.le_sample q d _) ?_).symm
    rw [t.len_sat_cheap h hd,t.len_sample_sat_small q d h.small,max_eq_left hd]
  · exact (S.bot_V hd _).trans (S.bot_V hd _).symm

theorem read_sup_cheap' (h : t.Cheap X) (k : t.Cheap Y) :
    t.read q d (X ⊔ Y) = t.read q d X ⊔ t.read q d Y := by
  rw [t.read_cheap' q d (t.cheap_sup' h k), t.read_cheap' q d h, t.read_cheap' q d k,
    t.sat_sup_cheap h k]
  rfl

end OAI.NumberTheory.ShaFiniteness.Tape
