module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Law
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Control
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreAction
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Analysis
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericLaws.GenericMore
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Extension principle for the generic-local jet law

Continuity in all the leaves including step profiles (at fixed width
and on fitting profiles). No fullness hypothesis etc. needed beyond
the indicated inputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open CategoryTheory.Langlands Combinatorics.Langlands

open ArithmeticIntersections Jet Filter Topology TimeGroup

variable {R : Arith} {A : R.Bundle} {P : PrimePlaces R} {r : ℝ} {t : Tape P r}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : Sample P G} {γ : ReturnGerm P}
variable {port : Port r} {w : ℝ} {f g : Profile G}

omit [CompactSpace G] in
theorem Input.OK.regular {x : Input A G} (ok : x.OK m) (ha : m.Action) (γ : ReturnGerm P) :
    Probe.Regular (x.localProbe m γ) := by
  cases x with
  | fixed _ =>
    refine .cuts fun _ => Metric.equicontinuousAt_iff_right.mpr fun ε h => ?_
    simpa
  | jet Y =>
    change m.Core A Y at ok
    refine .cuts fun z => Metric.equicontinuousAt_iff_right.mpr fun ε h => ?_
    filter_upwards [(ok.continuous.tendsto z).eventually (Metric.ball_mem_nhds _ h)] with u hu n
    rw [mul_assoc, mul_assoc u, ha.act_mul ok z, ha.act_mul ok u,
      ha.dist_act (ok.act_core _) (ok.act_core _), dist_comm]
    exact hu
  | step g => exact .marks (g.measurable.mul continuous_scale.measurable)

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] in
theorem Control.measurable_density (hc : Control γ A) (f : Profile G)
    {ι : Type*} (e : LatExpr ι) {X : ι → TimeGroup G → Probe A} (hX : ∀ i, Probe.Regular (X i)) :
    Measurable (density γ f e X) :=
  let hs := (continuous_scale (G := G)).measurable
  (hc.measurable_colen (fun z => mul_nonneg (f.nonneg z) (scale_pos z).le)
    (f.measurable.mul hs) e hX).div hs

variable {ε : ℝ} {x y : Input A G}

inductive Input.Nearby (ε : ℝ) : Input A G → Input A G → Prop
  | fixed (X) : Nearby ε (.fixed X) (.fixed X)
  | jet {X Y} (h : dist X Y ≤ ε) : Nearby ε (.jet X) (.jet Y)
  | step {a b} (h : dist a b ≤ ε) : Nearby ε (.step a) (.step b)


lemma Close.increase {X Y : TimeGroup G → Probe A} {d d' : ℝ}
    (h : Close f d X Y) (hle : d ≤ d') : Close f d' X Y :=
  let ⟨u, hi, hd, k⟩ := h
  ⟨u, hi, hd.trans hle, k⟩

theorem Input.Nearby.close (h : Nearby ε x y) (hε : 0 ≤ ε)
    (ha : m.Action) (hx : x.OK m) (hy : y.OK m)
    (f : Profile G) (γ : ReturnGerm P) :
    Close f ((f.mass + A.rank) * ε) (x.localProbe m γ) (y.localProbe m γ) := by
  have hr : 0 ≤ A.rank := R.rank_nonneg _
  cases h with
  | fixed _ => exact (Close.refl f _).increase (mul_nonneg (add_nonneg f.mass_nonneg hr) hε)
  | jet hd =>
    exact (Close.cuts f (r := ε) (fun _ _ => (ha.dist_act hx hy _).trans_le hd)).increase
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr) hε)
  | step hd =>
    exact (Close.steps f _ _).increase (by
      rw [mul_comm _ ε]
      exact mul_le_mul hd (le_add_of_nonneg_left f.mass_nonneg) hr hε)

private theorem supdist {S : R.Bundle} (a b c d : S.Cut) :
    dist (a ⊔ b) (c ⊔ d) ≤ dist a c + dist b d :=
  (le_add_of_nonneg_right dist_nonneg).trans (dist_sup_add_dist_inf ..)

abbrev Input.globalJetCut (l : t.Label G) (m : Sample P G)
    (port : Port r) (w : ℝ) (f : Profile G) (x : Input A G) :=
  x.globalCut (port.F l w) f (Jet.jet l m port w f A)

theorem Input.Nearby.dist_global (h : Nearby ε x y) (hε : 0 ≤ ε)
    (ht : 0 ≤ t.mult) (hl : GenericLaws l m)
    (hf : port.Fits w f) (hg : port.Fits w g)
    (hx : x.OK m) (hy : y.OK m) :
    dist (x.globalJetCut l m port w f) (y.globalJetCut l m port w g)
      ≤ t.mult * (dist f g * A.rank + (f.mass + A.rank) * ε) := by
  have hr : 0 ≤ A.rank := R.rank_nonneg _
  have pk (a b : Profile G) :
      dist ((tLeft A.gen).sub (port.F l w a)) ((tLeft A.gen).sub (port.F l w b)) ≤
        t.mult * (dist a b * A.rank) := by
    rw [Sb.dist_eq, (tLeft_scales _).sbDist_mul, ← Sb.dist_eq, ← mul_assoc, mul_comm _ A.rank]
    exact mul_le_mul_of_nonneg_left (hl.packet.dist_le hf.valid a b) hr
  cases h with
  | fixed X =>
    let Z : (A.tensor (port.S t w)).Cut := (tRight (port.S t w).gen).sub X
    exact (supdist Z _ Z _).trans (by
      rw [dist_self, zero_add]
      exact (pk _ _).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg (add_nonneg f.mass_nonneg hr) hε)) ht))
  | @jet X Y hd =>
    change dist (Jet.jet l m port w f A X) (Jet.jet l m port w g A Y) ≤ _
    apply (dist_triangle _ (Jet.jet l m port w f A Y) _).trans
    rw [hl.dist_jet hf hx hy]
    rw [mul_add, add_comm (_ * (dist _ _ * _))]
    apply add_le_add
    · rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ht
      exact (mul_le_mul_of_nonneg_left hd f.mass_nonneg).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr) hε)
    · apply (hl.dist_le hf hg hy).trans
      rw [mul_assoc, mul_comm (dist _ _) _]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sub_le_self _ ((len _).sb_nonneg Y)) dist_nonneg) ht
  | @step a b hd =>
    apply (pk (f ⊓ a) (g ⊓ b)).trans
    apply mul_le_mul_of_nonneg_left _ ht
    have hfg : dist (f ⊓ a) (g ⊓ b) ≤ dist f g + ε := by
      apply (dist_triangle _ (g ⊓ a) _).trans
      apply add_le_add (Profile.dist_inf_le ..)
      rw [inf_comm g, inf_comm g]
      exact (Profile.dist_inf_le ..).trans hd
    apply (mul_le_mul_of_nonneg_right hfg hr).trans
    rw [add_mul, mul_comm ε]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left f.mass_nonneg) hε)

variable {ι : Type}

abbrev Formula (l : t.Label G) (m : Sample P G) (γ : ReturnGerm P)
    (port : Port r) (w : ℝ) (f : Profile G) (e : LatExpr ι) (X : ι → Input A G) : Prop :=
  gap ⊤ (e.eval fun i => (X i).globalJetCut l m port w f) =
    t.mult * total γ f e (fun i => (X i).localProbe m γ)

private theorem gap_cost {S : R.Bundle} (e : LatExpr ι) {u v : ι → S.Cut}
    {d : ι → ℝ} (hd : ∀ i, dist (u i) (v i) ≤ d i) :
    dist (gap ⊤ (e.eval u)) (gap ⊤ (e.eval v)) ≤ e.cost d := by
  calc
    _ = |rk (e.eval v) - rk (e.eval u)| := by
      simp only [Real.dist_eq, gap, top_inf_eq]
      congr 1
      ring
    _ ≤ dist (e.eval v) (e.eval u) := by
      rw [dist_eq_rdist]
      exact abs_rk_sub_le_rdist ..
    _ ≤ _ := by
      rw [dist_comm]
      exact e.le_cost (fun h k => add_le_add h k) dist supdist
        (fun _ _ _ _ => (le_add_of_nonneg_left dist_nonneg).trans (dist_sup_add_dist_inf ..)) hd

private theorem cont_cost (e : LatExpr ι) (h : ℝ → ℝ) (hc : Continuous h) :
    Continuous (fun ε => e.cost (fun _ => h ε)) := by
  induction e <;> simp only [LatExpr.cost] <;> fun_prop

/-- Pass to the limit in an individual test of the jet law.
The input formulas need only hold at nearby leaves. -/
theorem Formula.of_approx {e : LatExpr ι} {X : ι → Input A G}
    (ha : m.Action) (hc : Control γ A) (ht : 0 ≤ t.mult) (hl : GenericLaws l m)
    (hf : port.Fits w f) (ok : ∀ i, (X i).OK m)
    (ap : ∀ ε, 0 < ε → ∃ (g : Profile G) (Y : ι → Input A G),
      port.Fits w g ∧ (∀ i, (Y i).OK m) ∧
      dist f g ≤ ε ∧ (∀ i, Input.Nearby ε (X i) (Y i)) ∧
      Formula l m γ port w g e Y) :
    Formula l m γ port w f e X := by
  let K (ε : ℝ) := ε * A.rank + (f.mass + A.rank) * ε
  let b (ε : ℝ) := e.cost (fun _ => t.mult * K ε) + t.mult * e.cost (fun _ => K ε)
  have cb : Continuous b :=
    (cont_cost e _ (by unfold K; fun_prop)).add (continuous_const.mul
      (cont_cost e K (by unfold K; fun_prop)))
  have b0 : b 0 = 0 := by simp [b, K, LatExpr.cost_zero]
  unfold Formula
  apply dist_le_zero.mp
  rw [← b0]
  refine ge_of_tendsto ((cb.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi 0)] with ε hε
  change 0 < ε at hε
  obtain ⟨g, Y, hg, ok', hfg, hn, F⟩ := ap ε hε
  have p : dist f g * A.rank + (f.mass + A.rank) * ε ≤ K ε := by
    have hr : 0 ≤ A.rank := R.rank_nonneg _
    exact add_le_add (mul_le_mul_of_nonneg_right hfg hr) le_rfl
  unfold Formula at F
  apply (dist_triangle _ (gap ⊤ (e.eval fun i => (Y i).globalJetCut l m port w g)) _).trans
  apply add_le_add
  · exact gap_cost e fun i =>
      ((hn i).dist_global hε.le ht hl hf hg (ok i) (ok' i)).trans
        (mul_le_mul_of_nonneg_left p ht)
  · rw [F, dist_comm, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg ht]
    apply mul_le_mul_of_nonneg_left _ ht
    exact (hc.total_compare g e (fun i => (ok i).regular ha γ) (fun i => (ok' i).regular ha γ)
      _ (fun i => (hn i).close hε.le ha (ok i) (ok' i) f γ)).trans
        (e.cost_mono fun i => p)

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
