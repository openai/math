module

public import OAI.NumberTheory.Langlands.LMS.Shadow
import OAI.NumberTheory.Langlands.LMS.Joint
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
import OAI.NumberTheory.Langlands.LMS.Rel
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Joint laws for pure disintegrations

After matching aggregate points along an isometric relation, all joint
laws of sampled ranks, gaps and distances agree, even for a relation which
doesn't span either system. Use relation extension, then joint determination.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

open Topology

variable {C : Ac} [Tensor C] [Rows C] {S T : LMS C}
  {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {ν : Measure Ξ} [IsProbabilityMeasure ν] {K : Ξ → LMS C}

/-- A σ-algebra of events simultaneously on both sample spaces, giving
identical probabilities. -/
structure TwinLaw (μ : Measure Ω) (ν : Measure Ξ) where
  events : MeasurableSpace (Ω ⊕ Ξ)
  mass {s} : MeasurableSet[events] s →
    NullMeasurableSet (Sum.inl ⁻¹' s) μ ∧ NullMeasurableSet (Sum.inr ⁻¹' s) ν ∧
      μ (Sum.inl ⁻¹' s) = ν (Sum.inr ⁻¹' s)

/-- Observables on the two spaces matched by a twin law. -/
@[expose] def TwinLaw.Match (m : TwinLaw μ ν) (f : Ω → ℝ) (g : Ξ → ℝ) : Prop :=
  Measurable[m.events] (Sum.elim f g)

/-- Simultaneous law for all ranks, gaps and distances of related points. -/
structure JointLaw (d : Disintegration S μ L) (e : Disintegration T ν K)
    (R : S.Rel T) extends TwinLaw μ ν where
  rank {A} {x : S A} {y} : R.has x y →
    toTwinLaw.Match (fun i => rk (d.rep x i)) (fun j => rk (e.rep y j))
  match_gap {A} {x x' : S A} {y y'} : R.has x y → R.has x' y' →
    toTwinLaw.Match (fun i => gap (d.rep x i) (d.rep x' i))
      (fun j => gap (e.rep y j) (e.rep y' j))
  match_dist {A} {x x' : S A} {y y'} : R.has x y → R.has x' y' →
    toTwinLaw.Match (fun i => dist (d.rep x i) (d.rep x' i))
      (fun j => dist (e.rep y j) (e.rep y' j))

private lemma rank_preserved {R : S.Rel T} (h : R.Isometric) {A}
    {x : S A} {y} (hx : R.has x y) : rk x = rk y := by
  have ex := BTMetric.dist_shift_left_sq x 0 1
  have ey := BTMetric.dist_shift_left_sq y 0 1
  rw [h (R.shift hx 1) (R.zero _), h hx (R.zero _), ey] at ex
  simpa using ex.symm

variable (d : Disintegration S μ L) (e : Disintegration T ν K)

private def paired (R : S.Rel T) : Family (Sum.elim L K) where
  has f := ∃ x y, R.has x y ∧ d.Rel x (fun i => f (.inl i)) ∧ e.Rel y (fun j => f (.inr j))
  zero A := ⟨_, _, R.zero A, d.rel_zero A, e.rel_zero A⟩
  act := by
    rintro A B f ⟨_, _, h, x, y⟩ g
    exact ⟨_, _, R.act h g, x.act g, y.act g⟩
  shift := by
    rintro A f ⟨_, _, h, x, y⟩ t
    exact ⟨_, _, R.shift h t, x.shift t, y.shift t⟩
  sum := by
    rintro A B f g ⟨_, _, h, x, y⟩ ⟨_, _, h', x', y'⟩ ab
    exact ⟨_, _, R.sum h h' ab, x.sum x' ab, y.sum y' ab⟩
  mul := by
    rintro A B f g ⟨_, _, h, x, y⟩ ⟨_, _, h', x', y'⟩
    exact ⟨_, _, R.mul h h', x.mul x', y.mul y'⟩

theorem exists_jointLaw [∀ i, (L i).Pure] [∀ j, (K j).Pure] {R : S.Rel T} (h : R.Isometric) :
    Nonempty (JointLaw d e R) := by
  obtain ⟨R', le, hi, hc⟩ := h.extend
  let F := paired d e R'
  have hf : Joint.LatticeClosed F := by
    constructor <;> rintro A f g ⟨_, _, h, x, y⟩ ⟨_, _, h', x', y'⟩
    · exact ⟨_, _, hc.sup h h', x.sup x', y.sup y'⟩
    · exact ⟨_, _, hc.inf h h', x.inf x', y.inf y'⟩
  have (z : Ω ⊕ Ξ) : (Sum.elim L K z).Pure := by cases z <;> simp <;> infer_instance
  have pair {A} {x : S A} {y} (hx : R.has x y) :
      F.has (A := A) (Sum.rec (d.rep x) (e.rep y)) :=
    ⟨_, _, le hx, d.rel_rep x, e.rel_rep y⟩
  exact ⟨{
    events := Joint.events F
    mass hs := Joint.mass_eq hf (by
      rintro A f ⟨_, _, h, x, y⟩
      exact ⟨x.avg_rk.integrable, y.avg_rk.integrable,
        x.avg_rk.integral_eq.trans ((rank_preserved hi h).trans y.avg_rk.integral_eq.symm)⟩) hs
    rank hx := by
      unfold TwinLaw.Match
      convert Joint.measurable_rk hf (pair hx) using 1
      funext z; cases z <;> rfl
    match_gap hx hx' := by
      unfold TwinLaw.Match
      convert Joint.measurable_gap hf (pair hx) (pair hx') using 1
      funext z; cases z <;> rfl
    match_dist hx hx' := by
      unfold TwinLaw.Match
      convert Joint.measurable_dist hf (pair hx) (pair hx') using 1
      funext z; cases z <;> rfl
  }⟩

end OAI.NumberTheory.Langlands.LMS

end

/-!
## Shadowing via joint laws
-/

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

open Topology

section
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} (m : TwinLaw μ ν)

private lemma transfer {f : Ω → ℝ} {g : Ξ → ℝ} {c : ℝ} (h : m.Match f g)
    (hf : ∀ᵐ i ∂μ, f i ≤ c) : ∀ᵐ j ∂ν, g j ≤ c :=
  ae_iff.mpr (((m.mass (h measurableSet_Iic).compl).2.2).symm.trans (ae_iff.mp hf))

variable [TopologicalSpace Ξ] (j : Ξ)

private def shadowFilter : Filter Ω where
  sets := {a | ∃ s, MeasurableSet[m.events] s ∧ Sum.inr ⁻¹' s ∈ 𝓝 j ∧
    ∀ᵐ i ∂μ, Sum.inl i ∈ s → i ∈ a}
  univ_sets := ⟨Set.univ, .univ, univ_mem, .of_forall fun _ _ => trivial⟩
  sets_of_superset := by
    rintro a b ⟨s, hs, hj, ha⟩ hab
    exact ⟨s, hs, hj, ha.mono fun _ h hi => hab (h hi)⟩
  inter_sets := by
    rintro a b ⟨s, hs, hsj, ha⟩ ⟨t, ht, htj, hb⟩
    exact ⟨s ∩ t, hs.inter ht, inter_mem hsj htj,
      (ha.and hb).mono fun _ h hi => ⟨h.1 hi.1, h.2 hi.2⟩⟩

private lemma neBot [ν.IsOpenPosMeasure] : (shadowFilter m j).NeBot := by
  constructor
  intro hb
  have h : ∅ ∈ shadowFilter m j := by rw [hb]; exact mem_bot
  revert h
  rintro ⟨s, hs, hj, h⟩
  have h0 : μ (Sum.inl ⁻¹' s) = 0 := by
    simpa using mem_ae_iff.mp (show (Sum.inl ⁻¹' s)ᶜ ∈ ae μ from h)
  exact (ν.measure_pos_of_mem_nhds hj).ne' ((m.mass hs).2.2.symm.trans h0)

private lemma le_ae : shadowFilter m j ≤ ae μ :=
  fun _ h => ⟨Set.univ, .univ, univ_mem, (eventually_mem_set.mpr h).mono fun _ h _ => h⟩

private lemma tendsto {f : Ω → ℝ} {g : Ξ → ℝ} (h : m.Match f g) (hg : Continuous g) :
    Tendsto f (shadowFilter m j) (𝓝 (g j)) := by
  intro a ha
  obtain ⟨b, hba, hb, hj⟩ := mem_nhds_iff.mp ha
  exact ⟨_, h hb.measurableSet, hg.continuousAt (hb.mem_nhds hj),
    .of_forall fun _ hi => hba hi⟩

end

public instance haveShadows : HaveShadows where
  exists_evalShadow d s _ h j := by
    obtain ⟨G, le, hi, hc⟩ := h.extend
    obtain ⟨m⟩ := exists_jointLaw d s.toDisintegration hi
    refine ⟨{
      good := ?_
      filter := shadowFilter m.toTwinLaw j
      neBot := neBot _ _
      le_ae := le_ae _ _
      tendsto_rk hx hy := tendsto _ _ (m.rank (le hx)) (s.continuous_rk hy)
      tendsto_gap hx hx' hy hy' :=
        tendsto _ _ (m.match_gap (le hx) (le hx')) (s.continuous_gap hy hy')
      tendsto_dist hx hx' hy hy' :=
        tendsto _ _ (m.match_dist (le hx) (le hx')) (s.continuous_dist hy hy')
    }⟩
    intro hb A x y hx ht
    refine s.complete _ (fun ε hε => ?_)
    obtain ⟨t, ha⟩ := ht ε hε
    have hp : G.has (chop 0 x t) (chop 0 y t) :=
      hc.sup (hc.inf (le hx) (G.shift (G.zero _) t)) (G.shift (G.zero _) (-t))
    refine ⟨chop 0 y t, hb (isScalarBound_chop ..),
      transfer _ (m.match_dist (le hx) hp) ?_⟩
    have eq : d.Rel (chop 0 x t) (fun i => chop 0 (d.rep x i) t) :=
      ((d.rel_rep x).inf ((d.rel_zero _).shift t)).sup ((d.rel_zero _).shift (-t))
    filter_upwards [ha, eq] with i hi he
    rwa [he]

end OAI.NumberTheory.Langlands.LMS
