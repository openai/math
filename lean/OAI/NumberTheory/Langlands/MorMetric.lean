module
public import OAI.NumberTheory.Langlands.LengthRanked
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Metric on morphisms

A measured abelian category enriches over normed abelian groups in a weak
sense (composition adds distance bounds). The graph embedding doubles
distances and has closed range. Thus length completeness of subobjects
implies completeness of morphisms.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open Filter Topology

variable {C : Ac} [Abel C] [Measured C] {X Y Z : C}

namespace Mor

instance : NormedAddCommGroup (Mor X Y) where
  norm f := (len C).rk f
  dist f g := (len C).rk (f - g)
  dist_self f := by simp
  dist_comm f g := by rw [← neg_sub, Length.rk_neg]
  dist_triangle f g h := by
    simpa using (len C).rk_add_le (f - g) (g - h)
  eq_of_dist_eq_zero := by
    intro f g h
    exact sub_eq_zero.mp ((len_faithful C).rk_eq_zero.mp h)
  dist_eq f g := by
    change (len C).rk (f - g) = (len C).rk (-f + g)
    rw [add_comm, ← sub_eq_add_neg, ← neg_sub, Length.rk_neg]

theorem norm_eq (f : Mor X Y) : ‖f‖ = (len C).rk f := rfl

theorem dist_eq (f g : Mor X Y) : dist f g = (len C).rk (f - g) := rfl

theorem dist_seq_left (f f' : Mor X Y) (g : Mor Y Z) :
    dist (f ≫ₐ g) (f' ≫ₐ g) ≤ dist f f' := by
  rw [dist_eq, ← sub_seq]
  exact (len C).rk_seq_le_left ..

theorem dist_seq_right (f : Mor X Y) (g g' : Mor Y Z) :
    dist (f ≫ₐ g) (f ≫ₐ g') ≤ dist g g' := by
  rw [dist_eq, ← seq_sub]
  exact (len C).rk_seq_le_right ..

theorem dist_seq (f f' : Mor X Y) (g g' : Mor Y Z) :
    dist (f ≫ₐ g) (f' ≫ₐ g') ≤ dist f f' + dist g g' :=
  (dist_triangle _ _ _).trans (add_le_add (dist_seq_left ..) (dist_seq_right ..))

theorem lipschitzWith_seq : LipschitzWith 2 (fun p : Mor X Y × Mor Y Z => p.1 ≫ₐ p.2) := by
  refine LipschitzWith.of_dist_le_mul fun p q => (dist_seq ..).trans ?_
  rw [NNReal.coe_ofNat, two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)

theorem gap_push_le_dist (f g : Mor X Y) (S : Sb X) :
    gap (f.push S) (g.push S) ≤ dist f g := by
  let T := g.push S
  have hz : S.incl ≫ₐ g ≫ₐ T.proj = 0 :=
    Mor.ext fun x => by
      simp only [seq_apply, zero_apply, Sb.proj_eq_zero]
      exact ⟨_, S.incl_mem x, rfl⟩
  rw [gap_push_eq_rk, ← sub_zero (S.incl ≫ₐ f ≫ₐ T.proj), ← hz, ← seq_sub, ← sub_seq]
  exact ((len C).rk_seq_le_right ..).trans ((len C).rk_seq_le_left ..)

theorem gap_pull_le_dist (f g : Mor X Y) (T : Sb Y) :
    gap (f.pull T) (g.pull T) ≤ dist f g := by
  rw [← g.gap_gc, dist_comm]
  exact (gap_anti_right (push_le_iff.mpr le_rfl) _).trans (gap_push_le_dist g f (f.pull T))

theorem lipschitzWith_push_prod :
    LipschitzWith 3 (fun p : Mor X Y × Sb X => p.1.push p.2) := by
  refine LipschitzWith.of_dist_le_mul fun p q => (dist_triangle _ (q.1.push p.2) _).trans ?_
  rw [NNReal.coe_ofNat, show (3:ℝ)=2+1 from by norm_num, add_mul, one_mul, two_mul]
  refine add_le_add (add_le_add ((gap_push_le_dist ..).trans (le_max_left ..)) ?_)
    ((dist_push_le ..).trans (le_max_right ..))
  exact (gap_push_le_dist ..).trans ((dist_comm ..).le.trans (le_max_left ..))

theorem lipschitzWith_pull_prod :
    LipschitzWith 3 (fun p : Mor X Y × Sb Y => p.1.pull p.2) := by
  refine LipschitzWith.of_dist_le_mul fun p q => (dist_triangle _ (q.1.pull p.2) _).trans ?_
  rw [NNReal.coe_ofNat, show (3:ℝ)=2+1 from by norm_num, add_mul, one_mul, two_mul]
  refine add_le_add (add_le_add ((gap_pull_le_dist ..).trans (le_max_left ..)) ?_)
    ((dist_pull_le ..).trans (le_max_right ..))
  exact (gap_pull_le_dist ..).trans ((dist_comm ..).le.trans (le_max_left ..))

@[fun_prop] theorem continuous_range : Continuous (range : Mor X Y → Sb Y) := by
  simpa [Function.comp_def] using lipschitzWith_push_prod.continuous.comp
    ((continuous_id (X := Mor X Y)).prodMk (continuous_const (y := ⊤)))

@[fun_prop] theorem continuous_ker : Continuous (ker : Mor X Y → Sb X) := by
  simpa [Function.comp_def] using lipschitzWith_pull_prod.continuous.comp
    ((continuous_id (X := Mor X Y)).prodMk (continuous_const (y := ⊥)))

end Mor

open bip

omit [Measured C] in
theorem Sb.isGraph_iff (S : Sb (bip X Y)) :
    S.IsGraph ↔ fst.push S = ⊤ ∧ S ⊓ fst.ker = ⊥ := by
  constructor
  · intro h
    obtain ⟨f,rfl⟩ := h.exists_graph
    refine ⟨top_unique fun x _ => ⟨pair x (f x), by simp⟩, bot_unique ?_⟩
    rintro p ⟨hf,hk⟩
    rw [Mor.mem_ker] at hk
    rw [Mor.mem_graph,hk] at hf
    exact el_ext (by simpa using hk) (by simpa using hf.symm)
  · rintro ⟨hd,hk⟩ x
    obtain ⟨p,hp,rfl⟩ := hd.ge (Sb.mem_top x)
    refine ⟨snd.act p, by simpa using hp, ?_⟩
    intro y hy
    have : pair (fst.act p) y - p = 0 := hk.le ⟨S.sub_mem hy hp, by simp⟩
    simpa using congrArg (snd.act ·) (sub_eq_zero.mp this)

namespace Mor

theorem rk_graph (f : Mor X Y) : rk f.graph = len C X := by
  obtain ⟨d,k⟩ := (Sb.isGraph_iff _).mp (Sb.isGraph_graph f)
  rw [Sb.rk_eq, ← (len C).sb_push_add fst, d, k,
    Length.sb_top, Length.sb_bot, add_zero]

theorem gap_graph (f g : Mor X Y) : gap f.graph g.graph = dist f g := by
  let h : Mor (bip X Y) Y := snd - fst ≫ₐ g
  have hk : h.pull ⊥ = g.graph :=
    Sb.ext fun p => by simp [h, sub_eq_zero]; exact eq_comm
  have hp : h.push f.graph = (f - g).range := by
    apply Sb.ext
    intro y
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨fst.act p, by simp [h, mem_graph.mp hp]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨pair x (f x), by simp [h]⟩
  rw [← hk, ← h.gap_gc, hp, gap, inf_bot_eq, Sb.rk_bot, sub_zero]
  rfl

theorem dist_graph (f g : Mor X Y) : dist f.graph g.graph = 2 * dist f g := by
  change gap _ _ + gap _ _ = _
  rw [gap_graph, gap_graph, dist_comm g, two_mul]

theorem lipschitzWith_graph : LipschitzWith 2 (graph : Mor X Y → _) :=
  LipschitzWith.of_dist_le_mul fun f g => by rw [dist_graph, NNReal.coe_ofNat]

theorem isClosed_isGraph : IsClosed {S : Sb (bip X Y) | S.IsGraph} := by
  let := RankMetric.topologicalLattice (Sb (bip X Y))
  simp only [Sb.isGraph_iff]
  exact (isClosed_eq fst.continuous_push continuous_const).inter
    (isClosed_eq (continuous_id.inf continuous_const) continuous_const)

instance [LengthComplete C] : CompleteSpace (Mor X Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf => ?_
  obtain ⟨S,hS⟩ := cauchySeq_tendsto_of_complete
    (lipschitzWith_graph.uniformContinuous.comp_cauchySeq hf)
  have h : S.IsGraph :=
    isClosed_isGraph.mem_of_tendsto hS (Eventually.of_forall fun _ => Sb.isGraph_graph _)
  obtain ⟨g,rfl⟩ := h.exists_graph
  refine ⟨g,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hS' := (tendsto_iff_dist_tendsto_zero.mp hS).div_const 2
  simpa [dist_graph] using hS'

end Mor

end OAI.NumberTheory.Langlands
