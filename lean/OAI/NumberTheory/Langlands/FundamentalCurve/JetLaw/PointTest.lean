module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Law
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.HighAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Control
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PortProfile
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Analysis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Local tests and parameter choice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open Combinatorics.Langlands

open ArithmeticIntersections Filter Topology TimeGroup

variable {R : Arith} {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (s : Sample P G) (γ : ReturnGerm P)
variable {A : R.Bundle}

/-- Step leaves for a pointwise density test with a margin `h`: shortened
high-slot step, then a further loss `h` for the low slot age in crossing.
The mark may be specified outside the depth interval (`window` clips). -/
def Input.test (z : TimeGroup G) (h l : ℝ) (a : Input A G) : Probe A :=
  match a with
  | .step g => .mark ((g z - h - h) * l)
  | _ => a.localProbe s γ z

variable {L} {ι : Type}

abbrev LowBox.test (e : LowBox L) (z : TimeGroup G) (a : Input A G) : Probe A :=
  Input.test s γ z e.h e.B.band.lower a

/-- The local colength target. -/
def LowBox.localTest (e : LowBox L) (z : TimeGroup G)
    (r : LatExpr ι) (a : ι → Input A G) : ℝ :=
  colen γ e.d r (fun i => e.test s γ z (a i))

private abbrev Params := ℝ × ℝ × ℝ × ℝ

private def depth (y : ℝ) (x : Params) : ℝ :=
  max 0 ((y - x.2.1 - x.2.1) * x.2.2.1)

omit [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
private theorem test_h (z : TimeGroup G) (a : Input A G) :
    Probe.ContinuousFamily (fun x : Params => a.test s γ z x.2.1 x.2.2.1) := by
  cases a with
  | fixed | jet => exact .cuts (fun _ => Metric.equicontinuousAt_iff_right.mpr
      fun ε h => by simp [h])
  | step g =>
    exact .marks (by fun_prop : Continuous
      (fun x : Params => (g z - x.2.1 - x.2.1) * x.2.2.1))

omit [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
private theorem near (hc : Control γ A) (f : Profile G) (r : LatExpr ι)
    (a : ι → Input A G) (z : TimeGroup G) {t M : ℝ}
    (lt : t < M * density γ f r (fun i => (a i).localProbe s γ) z) :
    ∀ᶠ x : Params in 𝓝 (0,0,scale z,scale z),
      x.2.2.2 * t < M *
        (colen γ (depth (f z) x) r (fun i => (a i).test s γ z x.2.1 x.2.2.1)
          - r.cost (fun _ => depth (f z) x * x.1)) := by
  have dc : Continuous (depth (f z)) := by unfold depth; fun_prop
  have cc (r : LatExpr ι) :
      Continuous (fun x => r.cost fun _ => depth (f z) x * x.1) := by
    induction r with
    | leaf => exact dc.mul continuous_fst
    | sup r t hr ht | inf r t hr ht => exact hr.add ht
  have cg := hc.continuous_colen (fun _ => le_max_left _ _) dc r
    (fun i => test_h s γ z (a i))
  refine (isOpen_lt (by fun_prop)
    (continuous_const.mul (cg.sub (cc r)))).mem_nhds ?_
  have e (a : Input A G) : a.test s γ z 0 (scale z) = a.localProbe s γ z := by
    cases a <;> simp [Input.test, Input.localProbe, Input.probe]
  simp only [Set.mem_ofPred_eq, Pi.mul_apply, Pi.sub_apply, depth, sub_zero,
    max_eq_right (mul_nonneg (f.nonneg_apply z) (scale_pos z).le),
    mul_zero, LatExpr.cost_zero, e]
  rwa [density, ← mul_div_assoc, lt_div_iff₀' (scale_pos z)] at lt

private theorem tube (hL : 0 < L) {p : Jet.Port L} {w} {f : Profile G}
    (fit : p.Fits w f) {z} (hf : 0 < f z)
    {s t} (hs : s ∈ 𝓝 (scale z)) (ht : t ∈ 𝓝 (scale z)) :
    ∃ I : FBand L, I.lower ∈ s ∧ I.upper ∈ t ∧
      (∀ b (hb : 0 < b), b ≤ f z → Jet.Port.slot ⟨I,b,hb⟩ ≤ p) ∧
      ∀ᶠ z' in 𝓝 z, 0 < f z' → z'.1.toAdd ∈ I.region := by
  let x := z.1.toAdd
  have q : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have l : Tendsto (fun d => x - d) (𝓝[>] 0) (𝓝 x) := by
    simpa using tendsto_const_nhds (x := x) |>.sub q
  have u : Tendsto (fun d => x + d) (𝓝[>] 0) (𝓝 x) := by
    simpa using tendsto_const_nhds (x := x) |>.add q
  have h : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d ∧ d ≤ L/2 ∧ Real.exp (x-d) ∈ s := by
    filter_upwards [Ioc_mem_nhdsGT (half_pos hL), l.rexp.eventually hs]
      with d hd he using ⟨hd.1,hd.2,he⟩
  have tc : Continuous (fun z : TimeGroup G => z.1.toAdd) := by fun_prop
  cases p with
  | tape =>
    obtain ⟨d,⟨hd,hd',hs⟩,ht⟩ := (h.and (u.rexp.eventually ht)).exists
    refine ⟨⟨x-d,x+d,by linarith,by linarith⟩,hs,ht,fun _ _ _ => Jet.Port.le_tape _,?_⟩
    filter_upwards [tc.continuousAt (Ioc_mem_nhds (sub_lt_self x hd)
      (lt_add_of_pos_right x hd))] with y hy _ using hy
  | slot B =>
    have g y (hy : 0 < f y) : y.1.toAdd ∈ B.band.region ∧ f y ≤ B.age := by
      have k : f y ≤ B.profile y := fit y
      rw [B.profile_apply] at k
      split at k
      · exact ⟨by assumption,k⟩
      · exact False.elim (k.not_gt hy)
    obtain ⟨⟨lx,ux⟩,le⟩ := g z hf
    have tu : Tendsto (fun d => min (x + d) B.band.hi) (𝓝[>] 0) (𝓝 x) :=
      by
        have eu : min x B.band.hi = x := min_eq_left ux
        simpa only [eu] using u.min (tendsto_const_nhds (x := B.band.hi))
    obtain ⟨d,⟨hd,hd',hs⟩,ht,kl⟩ :=
      (h.and ((tu.rexp.eventually ht).and (l.eventually (le_mem_nhds lx)))).exists
    have a := sub_lt_self x hd
    have b := lt_add_of_pos_right x hd
    refine ⟨⟨x-d,min (x+d) _,lt_min (a.trans b) (a.trans_le ux),
      by linarith [min_le_left (x+d) B.band.hi]⟩,hs,ht,
      fun _ _ k => ⟨⟨kl,min_le_right ..⟩,k.trans le⟩,?_⟩
    filter_upwards [tc.continuousAt (Ioc_mem_nhds a b)] with y hy k
    exact ⟨hy.1,le_min hy.2 (g y k).1.2⟩

/-- Choose parameters meeting a strict local minorization target. Do this
by continuity in numerical parameters at the point. The expression and
probe cuts all stay fixed aside from step depths. -/
theorem choose_test (hc : Control γ A) (hL : 0 < L)
    {p : Jet.Port L} {w} {f : Profile G} (fit : p.Fits w f)
    (r : LatExpr ι) (a : ι → Input A G) {z} (hf : 0 < f z)
    {t M : ℝ} (lt : t < M * density γ f r (fun i => (a i).localProbe s γ) z) :
    ∃ ε > 0, ∀ H > 0, ∃ e : LowBox L, e.h ≤ H ∧
      Jet.Port.slot e.B ≤ p ∧ e.B.age < f z ∧
      (∀ᶠ z' in 𝓝 z, 0 < f z' → z'.1.toAdd ∈ e.B.band.region) ∧
      e.B.band.upper * t <
        M * (e.localTest s γ z r a - r.cost (fun _ => e.d * ε)) := by
  obtain ⟨U,hu,V,hv,h⟩ := mem_nhds_prod_iff.mp (near s γ hc f r a z lt)
  have ev : ∀ᶠ ε in 𝓝[>] 0, ε ∈ U := nhdsWithin_le_nhds hu
  have ep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,εu,hε⟩ := (ev.and ep).exists
  refine ⟨ε,hε,fun H hH => ?_⟩
  obtain ⟨U',hu',V',hv',hy⟩ := mem_nhds_prod_iff.mp hv
  obtain ⟨U'',hu'',V'',hv'',hy'⟩ := mem_nhds_prod_iff.mp hv'
  obtain ⟨I,il,iu,le,nh⟩ := tube hL fit hf hu'' hv''
  have ev : ∀ᶠ h in 𝓝[>] 0, h ∈ U' := nhdsWithin_le_nhds hu'
  obtain ⟨d,du,hd,dk⟩ := (ev.and
    (Ioo_mem_nhdsGT (lt_min hH (half_pos hf)))).exists
  have hd : 0 < d := hd
  have db : d < f z - d := by linarith [(lt_min_iff.mp dk).2]
  let B : Box L := ⟨I,f z - d,hd.trans db⟩
  let e : LowBox L :=
    { B := B, h := d, pos := hd, lt := db
      d := depth (f z) (ε,d,I.lower,I.upper)
      nonneg := le_max_left ..
      le := max_le (mul_nonneg (sub_nonneg.mpr db.le) I.lower_pos.le) le_rfl }
  refine ⟨e,(lt_min_iff.mp dk).1.le,le _ _ (sub_le_self _ hd.le),sub_lt_self _ hd,nh,?_⟩
  exact @h (ε,d,I.lower,I.upper) ⟨εu,hy ⟨du,hy' ⟨il,iu⟩⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
