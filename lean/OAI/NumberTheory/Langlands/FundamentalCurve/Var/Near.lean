module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Clear.Near

/-!
# Meets of recovered Strolls
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m d : Machine D.P} {E : N}
variable {T : Rule m E} {X : M.Sq m.A.pos} {z : M.Rect m.A.pos Unit}
variable {k total : ℝ}
variable {L Q : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice Q] [Ranked Q] [CutOK Q]

variable {ι : Type} [Fintype ι]
variable [MetricSpace Q] [RankMetric Q] {P : Parlor g V ι E Q}
variable {Y : M.Sq ι} {B : Book g ι m}
variable {A R : ℝ}
variable {income : ℝ → M.Probe ι → ℝ}

variable {ε δ : ℝ} [SurfaceTheorem]

lemma Arc.Legal.mass_lattice (p : D.Legal m X) (ht : D.Formula T)
    {U : Rule m E} (hu : D.Formula U) :
    D.mass (T ⊔ U) X + D.mass (T ⊓ U) X = D.mass T X + D.mass U X := by
  obtain ⟨_,i,w⟩ := p.exists_at
  rw [w.weight p (ht.sup hu), w.weight p (ht.inf hu), w.weight p ht,w.weight p hu,
    Rule.weight,Rule.weight,Rule.weight,Rule.weight, ← add_div, ← add_div]
  congr 1
  exact rk_sup_add_rk_inf (T _ i) (U _ i)

namespace Parlor

/-- One walked approximation. -/
structure Touch (P : Parlor g V ι E Q) (Y : M.Sq ι) (B : Book g ι m)
    (T : Rule m E) (u : Q) (ε : ℝ) : Prop where
  formula : D.Formula T
  dist : rdist u (P.view B T) ≤ ε
  walk : B.Walk T Y (ε - P.glow Y u)

variable {u v : Q}

omit [SurfaceTheorem] [MetricSpace Q] [RankMetric Q] in
lemma Touch.widen (h : P.Touch Y B T u δ) (e : δ ≤ ε) : P.Touch Y B T u ε :=
  ⟨h.formula,h.dist.trans e,h.walk.widen (sub_le_sub_right e _)⟩

omit [MetricSpace Q] [RankMetric Q] in
lemma Touch.extend (h : P.Touch Y B T u ε) (p : M.PSD Y)
    {B' : Book g ι d} {i} (w : B.Into B' i) :
    P.Touch Y B' (T.extend i) u ε :=
  ⟨h.formula.extend _,by rw [P.extend w]; exact h.dist,h.walk.extend h.formula p w⟩

variable [PriceTheorem] [GrowthTheorem]

lemma Touch.fuse (a : V.Resident) (p : M.PSD Y)
    (le : u ≤ v) (hv : P.Clear v) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {m : Machine D.P} {B : Book g ι m} {T U},
      P.Touch Y B T u δ → P.Touch Y B U v δ →
      P.Touch Y B (T ⊓ U) u ε := by
  obtain ⟨r,pr,w⟩ := Metric.mem_nhds_iff.mp
    (hv.upper a p (show P.glow Y v < P.glow Y v + ε/2 by linarith))
  let δ := min (r/4) (ε/4)
  have hr : δ + δ < r := by linarith [show δ ≤ r/4 from min_le_left ..]
  have hk : δ ≤ ε/4 := min_le_right ..
  refine ⟨δ, by unfold δ; positivity, ?_⟩
  intro m B T U ht hu
  have d := (rdist_sup_add_rdist_inf _ _ _ _).trans (add_le_add ht.dist hu.dist)
  rw [sup_eq_right.mpr le,inf_eq_left.mpr le, ← P.sup B ht.formula hu.formula,
    ← P.inf] at d
  have f := ht.formula.sup hu.formula
  refine ⟨ht.formula.inf hu.formula,
    (le_add_of_nonneg_left (rdist_nonneg ..)).trans (d.trans (by linarith)),
    Book.walk_iff.mpr ?_⟩
  have b : P.view B (T ⊔ U) ∈ Metric.ball v r := by
    rw [Metric.mem_ball,dist_comm,dist_eq_rdist]
    exact (le_add_of_nonneg_right (rdist_nonneg ..)).trans_lt (d.trans_lt hr)

  have c := crawl0 a f p (neg_lt_neg (w b (P.clear a B f)))
  filter_upwards [c,Book.walk_iff.mp ht.walk, Book.walk_iff.mp hu.walk,self_mem_nhdsWithin]
    with z c t s (pz : 0 < z)
  linarith only [c,t,s, mul_le_mul_of_nonneg_left hk pz.le,
    B.legal.mass_lattice ht.formula hu.formula,
    (B.swing_legal (p.smul pz.le)).mass_lattice ht.formula hu.formula]

lemma Clear.touch (a : V.Resident) (p : M.PSD Y) (h : P.Clear u) (he : 0 < ε) :
    ∃ m, ∃ B : Book g ι m, ∃ T, P.Touch Y B T u ε := by
  obtain ⟨_,⟨_,B,T,ht,rfl,w⟩,d⟩ := h.near a p
    (show -P.glow Y u < ε - P.glow Y u by linarith)
    (Metric.ball_mem_nhds u he)
  refine ⟨_,B,T,ht,?_,w⟩
  rw [← dist_eq_rdist, dist_comm]
  exact (Metric.mem_ball.mp d).le

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
