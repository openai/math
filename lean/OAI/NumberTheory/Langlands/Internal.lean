module

public import OAI.NumberTheory.Langlands.GradingMean
public import OAI.NumberTheory.Langlands.Rep
import OAI.Logic.Langlands.PathInternal.PathInternalMetric
import OAI.NumberTheory.Langlands.UFrame.Saturation
import Mathlib.Topology.Algebra.Ring.Real

/-!
Internal families of limiting flags, indexed by paths.
Core prerequisites bundled in `CutRepAPI` (assume as instance, to prove separately).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open _root_.Filter

variable {I : Type} {U : UFrame I} {X Y : CutSeq.{0,0} U}

abbrev CutSeq.Rows (X : CutSeq U) := ∀ i, Score2 (X.L i)

/-- Compatibility of strong representatives at limit, and completeness of flag space. -/
class CutRepAPI : Prop where
  complete {I : Type} {U : UFrame I} (X : CutSeq.{0,0} U) :
    CompleteSpace X.Flags
  surj {I : Type} {U : UFrame I} [U.CI] (X : CutSeq.{0,0} U) (F : X.Flags) :
    ∃ x, X.Rep x F
  dist {I : Type} {U : UFrame I} [U.CI] {X : CutSeq.{0,0} U} {x F y G} :
    X.Rep x F → X.Rep y G →
      Tendsto (fun i => dist (x i) (y i)) U.f (nhds (dist F G))
  close {I : Type} {U : UFrame I} [U.CI] {X : CutSeq.{0,0} U} {x F} {y : X.Rows} :
    X.Rep x F → Tendsto (fun i => Dist.dist (y i) (x i)) U.f (nhds 0) → X.Rep y F
  coneAdd {I : Type} {U : UFrame I} [U.CI] {X : CutSeq.{0,0} U} {x F y G} :
    X.Rep x F → X.Rep y G → X.Rep (fun i => coneAdd (x i) (y i)) (coneAdd F G)
  dilate {I : Type} {U : UFrame I} [U.CI] {X : CutSeq.{0,0} U} {x F} {c : I → ℝ} {a} :
    X.Rep x F → Tendsto c U.f (nhds a) →
      X.Rep (fun i => dilate (c i) (x i)) (dilate a F)
  exists_iff {I : Type} {U : UFrame I} [U.CI] (X : CutSeq.{0,0} U) (x : X.Rows) :
    (∃ F, X.Rep x F) ↔ ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, ∀ᶠ i in U.f, ∃ y : Score2 (X.L i),
        y.InRange (-n) n ∧ Dist.dist (x i) y < ε

namespace CutSeq

open Logic.Langlands

abbrev Internal {M : I → Type*} (X : CutSeq.{0,0} U) (f : (∀ i, M i) → X.Flags) : Prop :=
  PathInternal X.Rep f

variable {M : I → Type*}
  [CutRepAPI] [U.CI]

theorem zero_rep (X : CutSeq.{0,0} U) : X.Rep (fun _ => 0) 0 := by
  obtain ⟨_, h⟩ := CutRepAPI.surj X 0
  simpa only [zero_dilate] using CutRepAPI.dilate h (tendsto_const_nhds (x := 0))


theorem Rep.tendsto_pairing {x F y G} (hx : X.Rep x F) (hy : X.Rep y G) :
    Tendsto (fun i => pairing (x i) (y i)) U.f (nhds (pairing F G)) :=
  ((((CutRepAPI.dist hx X.zero_rep).pow 2).add ((CutRepAPI.dist hy X.zero_rep).pow 2)).sub
    ((CutRepAPI.dist hx hy).pow 2)).div_const 2

variable {f g : (∀ i, M i) → X.Flags}

namespace Internal

theorem const (F : X.Flags) : X.Internal (fun _ : ∀ i, M i => F) :=
  (CutRepAPI.surj X F).elim (fun _ h => PathInternal.const h)

theorem pairing (hf : X.Internal f) (hg : X.Internal g) :
    U.RealInternal (fun s => pairing (f s) (g s)) :=
  PathInternal.map₂ hf hg (fun _ => Langlands.pairing) Rep.tendsto_pairing

theorem dist (hf : X.Internal f) (hg : X.Internal g) :
    U.RealInternal (fun s => dist (f s) (g s)) :=
  PathInternal.map₂ hf hg (fun _ => Dist.dist) CutRepAPI.dist

theorem coneAdd (hf : X.Internal f) (hg : X.Internal g) :
    X.Internal (fun s => coneAdd (f s) (g s)) :=
  PathInternal.map₂ hf hg (fun _ => Langlands.coneAdd) CutRepAPI.coneAdd

theorem dilate' {a : (∀ i, M i) → ℝ} (hf : X.Internal f) (ha : U.RealInternal a) :
    X.Internal (fun s => dilate (a s) (f s)) :=
  PathInternal.map₂ hf ha (fun _ x c => dilate c x) CutRepAPI.dilate

theorem dilate (hf : X.Internal f) (a : ℝ) :
    X.Internal (fun s => dilate a (f s)) :=
  hf.dilate' (.const a)

end Internal

omit [CutRepAPI] [U.CI] in
private theorem internal_empty (h : ¬ ∀ i, Nonempty (M i)) : X.Internal f :=
  ⟨fun _ _ => 0, fun s => (h (fun i => ⟨s i⟩)).elim⟩

theorem internal_of_approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, X.Internal g ∧ ∀ s, dist (g s) (f s) < ε) :
    X.Internal f := by
  by_cases hm : ∀ i, Nonempty (M i)
  · refine PathInternal.of_approx U (fun _ => 1) (CutRepAPI.surj X) (fun hx hy => ?_)
      (fun hx h => ?_) h
    · simpa using CutRepAPI.dist hx hy
    · exact CutRepAPI.close hx (by simpa using h)
  · exact internal_empty hm


omit [CutRepAPI] in
private theorem internal_tests {K : Type*} [Countable K]
    (P : ∀ i, K → M i → Score2 (X.L i) → Prop)
    (ex : ∀ s : ∀ i, M i, ∃ x : X.Rows, ∀ k, ∀ᶠ i in U.f, P i k (s i) (x i))
    (ok : ∀ s x, (∀ k, ∀ᶠ i in U.f, P i k (s i) (x i)) → X.Rep x (f s)) :
    X.Internal f := by
  classical
  by_cases hm : ∀ i, Nonempty (M i)
  swap
  · exact internal_empty hm
  let Q (i) (k) (y : M i → Score2 (X.L i)) := ∀ m, P i k m (y m)
  have hf (t : Finset K) : ∀ᶠ i in U.f, ∃ y, ∀ k ∈ t, Q i k y := by
    have he : ∀ᶠ i in U.f, ∀ m, ∃ z, ∀ k ∈ t, P i k m z := by
      refine U.eventually_forall.mpr (fun s => ?_)
      obtain ⟨x, hx⟩ := ex s
      have h : ∀ᶠ i in U.f, ∀ k ∈ t, P i k (s i) (x i) :=
        (eventually_all_finset t).mpr (fun k _ => hx k)
      exact h.mono (fun _ hi => ⟨_, hi⟩)
    filter_upwards [he] with i hi
    choose y hy using hi
    exact ⟨y, fun k hk m => hy m k hk⟩
  have inst (i) : Nonempty (M i → Score2 (X.L i)) := ⟨fun _ => 0⟩
  obtain ⟨y, hy⟩ := U.saturation hf
  exact ⟨y, fun s => ok s _ (fun k => (hy k).mono (fun _ hi => hi _))⟩

theorem internal_of_cuts (c : ∀ i, M i → ℝ → X.L i)
    (hc : ∀ s, X.Cuts (fun i => c i (s i)) (f s))
    (hm : U.RealInternal (fun s => pairing (f s) (f s))) :
    X.Internal f := by
  simp only [Score2.pairing_eq] at hm
  obtain ⟨r, hr⟩ := hm
  let P (i) (k : ℚ × ℚ × ℚ) (m) (x : Score2 (X.L i)) : Prop :=
    let a : ℝ := k.1
    let b : ℝ := k.2.1
    let ε : ℝ := k.2.2
    0 < ε → |x.pair x - r i m| < ε ∧
      (a < b → gap (c i m b) (x.ge a) < ε ∧ gap (x.ge b) (c i m a) < ε)
  refine internal_tests P (fun s => ?_) (fun s x hx => ?_)
  · obtain ⟨x, hx⟩ := CutRepAPI.surj X (f s)
    refine ⟨x, ?_⟩
    rintro ⟨a,b,ε⟩
    dsimp only [P]
    by_cases he : (0 : ℝ) < ε
    swap
    · exact .of_forall (fun _ h => (he h).elim)
    have ht : Tendsto (fun i => |(x i).pair (x i) - r i (s i)|) U.f (nhds 0) := by
      simpa using (hx.moment.sub (hr s)).abs
    have hf := ht.eventually (gt_mem_nhds he)
    by_cases hab : (a : ℝ) < b
    swap
    · exact hf.mono (fun _ hi _ => ⟨hi, fun h => (hab h).elim⟩)
    have small {y z : X.Sec} (h : X.lim y ≤ X.lim z) :
        ∀ᶠ i in U.f, gap (y i) (z i) < ε :=
      (X.tendsto_gap y z).eventually (gt_mem_nhds (by rwa [gap_eq_zero.mpr h]))
    filter_upwards [hf, small ((hc s).sandwich hx.cuts hab), small (hx.cuts.sandwich (hc s) hab)]
      with i hi h₁ h₂
    exact fun _ => ⟨hi, fun _ => ⟨h₁,h₂⟩⟩
  · have ht : Tendsto (fun i => (x i).pair (x i) - r i (s i)) U.f (nhds 0) := by
      refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn he
      filter_upwards [hx (0,0,q)] with i hi
      rw [Real.dist_eq, sub_zero]
      exact (hi hq).1.trans hq'
    have hl {y z : X.Sec} (h : ∀ q : ℚ, (0 : ℝ) < q → ∀ᶠ i in U.f, gap (y i) (z i) < q) :
        X.lim y ≤ X.lim z := by
      refine gap_eq_zero.mp (le_antisymm ?_ (gap_nonneg _ _))
      by_contra! hn
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hn
      exact hq'.not_ge (le_of_tendsto (X.tendsto_gap y z) ((h q hq).mono (fun _ hi => hi.le)))
    refine ⟨RankLimit.HasScore.of_sandwich Rat.denseRange_cast ?_ ?_, ?_⟩
    · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hab
      exact ((hc s).lower b).trans (hl fun q hq =>
        (hx (a,b,q)).mono (fun _ hi => ((hi hq).2 hab).1))
    · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hab
      exact le_trans (hl fun q hq => (hx (a,b,q)).mono (fun _ hi => ((hi hq).2 hab).2))
        ((hc s).upper a)
    · simpa using ht.add (hr s)


/-- Internal map criterion; allows the macro map to vary with the path. -/
theorem Internal.mapFamily (hf : X.Internal f) (k : (∀ i, M i) → X.Map Y)
    (p : ∀ i, M i → X.L i → Y.L i)
    (hp : ∀ s x, (k s).map (X.lim x) = Y.lim (fun i => p i (s i) (x i))) :
    Y.Internal (fun s => (k s).flag (f s)) := by
  have hm := hf.pairing hf
  obtain ⟨x, hx⟩ := hf
  refine internal_of_cuts (fun i m t => p i m ((x i m).ge t)) (fun s => ?_) ?_
  · exact ((hx s).cuts.map (k s)).congr fun _ => ((k s).map_lim _).symm.trans (hp s _)
  · simpa only [pairing_self, Map.radius] using hm

theorem Internal.map (hf : X.Internal f) (k : X.Map Y) :
    Y.Internal (fun s => k.flag (f s)) :=
  hf.mapFamily (fun _ => k) (fun i _ => k.micro i) (fun _ => k.map_lim)

end OAI.NumberTheory.Langlands.CutSeq

namespace OAI.NumberTheory.Langlands.GradeSeq.Patch

open _root_.Filter
variable {I : Type} {U : UFrame I} [U.CI] [CutRepAPI]
  {X Y : GradeSeq.{0,0} U} {B : Batch.{0,0} U}
  {M : I → Type*}
  {w : I → PosReal} {f : (∀ i, M i) → ((X.win w).power B).Flags}

/-- Assembly preserves internality even with a varying presentation, given
internal representatives for the micro assembly maps themselves. -/
theorem internal_assembleFlag_family
    {H : (∀ i, M i) → X.Hom Y} (P : ∀ s, Patch (H s) B)
    (hw : ∀ s, (P s).Full w)
    (p : ∀ i, M i → ((X.win w).power B).L i → (Y.win w).L i)
    (hp : ∀ s, ∀ᶠ i in U.f, ∀ x, ((P s).atIndex i).assemble (w i) x = p i (s i) x)
    (hf : ((X.win w).power B).Internal f) :
    (Y.win w).Internal (fun s => (P s).assembleFlag w (f s)) := by
  simp only [fun s => (P s).assembleFlag_eq (hw s)]
  exact hf.mapFamily _ p (fun s _ =>
    ((P s).assembleMap (hw s)).map_lim_of_eq ((hp s).mono fun _ hi => hi _))

theorem internal_assembleFlag
    {H : X.Hom Y} (P : Patch H B) (hw : P.Full w)
    (hf : ((X.win w).power B).Internal f) :
    (Y.win w).Internal (fun s => P.assembleFlag w (f s)) := by
  rw [P.assembleFlag_eq hw]
  exact hf.map _

end OAI.NumberTheory.Langlands.GradeSeq.Patch
