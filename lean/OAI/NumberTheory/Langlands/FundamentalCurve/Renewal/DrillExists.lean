module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Drill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Ballroom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.ScaleStep
import OAI.NumberTheory.Langlands.ED.Pinch
import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
import OAI.NumberTheory.Langlands.TimeGroup.Back

/-!
# Existence of focused sequences by amplification

For a dense set of lists, start with a representing horizontal family
and run amplification to lower both dust and flaw, correcting for
the central drift. Then diagonalize to reach any list.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Arith Filter Topology TopologicalSpace

private theorem diagonal {D E : Type} [TopologicalSpace D] [TopologicalSpace E]
    [FirstCountableTopology D] [FirstCountableTopology E]
    {S : Type*} (p : S → Prop) (f : S → D) (g : S → E) (y : E)
    (hd : Dense {x | ∃ s : ℕ → S, (∀ i, p (s i)) ∧
      Tendsto (fun i => f (s i)) atTop (𝓝 x) ∧
      Tendsto (fun i => g (s i)) atTop (𝓝 y)})
    (x : D) :
    ∃ s : ℕ → S, (∀ i, p (s i)) ∧
      Tendsto (fun i => f (s i)) atTop (𝓝 x) ∧
      Tendsto (fun i => g (s i)) atTop (𝓝 y) := by
  have h : (x,y) ∈ closure ((fun s => (f s,g s)) '' {s | p s}) := by
    refine closure_minimal ?_
      (isClosed_closure.preimage (continuous_id.prodMk continuous_const)) (hd x)
    rintro _ ⟨s,ps,a,b⟩
    exact mem_closure_of_tendsto (a.prodMk_nhds b) (.of_forall fun i => ⟨_,ps i,rfl⟩)
  obtain ⟨u,hu,t⟩ := mem_closure_iff_seq_limit.mp h
  choose s ps e using hu
  have l := t.congr (fun i => (e i).symm)
  exact ⟨s,ps,l.fst_nhds,l.snd_nhds⟩

variable {d : Type} [Fintype d]

private theorem marks_limit [DecidableEq d] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (u : ℕ → (d → ℂ) →ₗ[ℂ] V) (v : (d → ℂ) →ₗ[ℂ] V)
    (h : ∀ i, Tendsto (fun n => u n (Pi.single i 1)) atTop (𝓝 (v (Pi.single i 1))))
    (x) : Tendsto (fun n => u n x) atTop (𝓝 (v x)) := by
  rw [show x = ∑ i, x i • Pi.single i (1:ℂ) from by
    ext; simp [Finset.sum_apply, Pi.single_apply]]
  simp_rw [map_sum, map_smul]
  exact tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.smul (h i))

namespace Ballroom

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable [DeviationAPI]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {m : PrimeMotion P G} {s : Scalar R} {c : Bool}
variable (h : Ballroom m s c)
include h
local notation "H" => m.horiz c
local notation "σ" => m.scalar s c
local notation "V" => m.heightRep s c
local notation "mark" => m.D.sub.hvec s c
local notation "tr" => m.D.translate c

private theorem drill_of_tendsto {v : (d → ℂ) →ₗ[ℂ] V}
    {q : ℕ → TimeGroup G} {A : ℕ → Diagram d (H).R.B}
    (ce : ∀ i z, Commute z (q i)) (a : ∀ i, Step m s c (A i))
    (t : ∀ x, Tendsto (fun i => (V).ρ (q i) (mark (A i) x)) atTop (𝓝 (v x)))
    (dust : Tendsto (fun i => dust (A i)) atTop (𝓝 0))
    (ff : ∀ x : d → GaussRat, Tendsto
      (fun i => flaw m s c (A i) (GaussRat.toComplex ∘ x)) atTop (𝓝 0)) :
    Drill atTop m s c v q A := by
  let := h.compatible
  refine ⟨ce,fun i => (a i).horizontal,fun W => ?_,t⟩
  have norm (x : d → GaussRat) :
      Tendsto (fun i => ‖mark (A i) (GaussRat.toComplex ∘ x)‖^2)
        atTop (𝓝 (score v (Width.sq x))) := by
    rw [score_sq]
    exact ((t _).norm.pow 2).congr fun i => congrArg (· ^ 2)
      (m.unitary_heightRep s c (q i) _)
  rw [← sub_zero (score v W)]
  refine peaks_all A h.scalar (fun i => (a i).horizontal) (fun i => (a i).rank)
    (isScore_score v) (U := 0) ?_ ?_ ?_ W
  · rw [sub_zero, (isScore_score v).zero]
    exact ⟨tendsto_const_nhds.congr fun i => ((a i).rank 0).symm, dust⟩
  · intro x
    have f := (ff x).add (norm x)
    rw [zero_add] at f
    exact f.congr fun i => sub_add_cancel ..
  · intro x
    exact (norm x).congr fun i => congrArg (· ^ 2) (h.norm_mark (a i).horizontal _)

theorem drill_of_correctors {z : TimeGroup G} (hz : z.scale = 1/4)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (u : ℕ → TimeGroup G) (hu : ∀ i z, Commute z (u i))
    (correct : ∀ y : V, Tendsto (fun i => (V).ρ (u i) ((V).ρ (z⁻¹ ^ k i) y)) atTop (𝓝 y))
    (v : (d → ℂ) →ₗ[ℂ] V) :
    ∃ (r : ℕ → ℕ) (A : _), Drill atTop m s c v (u ∘ r) A := by
  classical
  let := h.compatible
  let S := ℕ × Diagram d (H).R.B
  obtain ⟨r,p,t,b⟩ := diagonal
    (fun a : S => Step m s c a.2)
    (fun a i => (V).ρ (u a.1) (mark a.2 (Pi.single i 1)))
    (fun a => (dust a.2, fun x => flaw m s c a.2 (GaussRat.toComplex ∘ x)))
    (0,0) (by
      refine h.dense_step.mono ?_
      rintro y ⟨A,a,e⟩
      choose B st dust flaw mark_eq using fun i => h.amplify hz a (k i)
      have pow : Tendsto (fun i => (2:ℝ)^k i) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp hk
      refine ⟨fun i => (i,B i),st,tendsto_pi_nhds.mpr ?_,
        (squeeze_zero (fun i => dust_nonneg (B i)) dust
          (tendsto_const_nhds.div_atTop pow)).prodMk_nhds
          (tendsto_pi_nhds.mpr ?_)⟩
      · intro j
        rw [← e j]
        exact (correct _).congr fun i => congrArg _ (mark_eq i _).symm
      · intro x
        exact (tendsto_const_nhds.div_atTop pow).congr fun i => (flaw i _).symm)
    (fun i => v (Pi.single i 1))
  refine ⟨fun i => (r i).1, fun i => (r i).2, h.drill_of_tendsto
    (fun i => hu _) p ?_ b.fst_nhds (fun x => tendsto_pi_nhds.mp b.snd_nhds x)⟩
  exact marks_limit (fun i =>
    ((V).ρ (u (r i).1)).toLinearMap.comp (mark (r i).2)) v
    (tendsto_pi_nhds.mp t)

omit [Division] [Division.Laws] [PencilExtension] [DeviationAPI] [TopologicalSpace G] h in
private theorem shift : ∃ z : TimeGroup G, z.scale = 1/4 ∧ ∀ t, Commute t z := by
  refine ⟨TimeGroup.tauBack (Real.log 4), ?_, fun t => TimeGroup.commute_tauBack t _⟩
  rw [TimeGroup.scale_tauBack, Real.exp_neg, Real.exp_log (by norm_num), one_div]

theorem drill (v : (d → ℂ) →ₗ[ℂ] V) :
    ∃ (q : ℕ → TimeGroup G) (A : _), Drill atTop m s c v q A := by
  obtain ⟨z,hz,cz⟩ := shift (G := G)
  obtain ⟨r,A,a⟩ := h.drill_of_correctors hz tendsto_id (fun n => (z⁻¹ ^ n)⁻¹)
    (fun n t => ((cz t).inv_right.pow_right n).inv_right) (fun y =>
      tendsto_const_nhds.congr fun n => ((V).ρ_inv_ρ (z⁻¹ ^ n) y).symm) v
  exact ⟨_,_,a⟩

theorem drill_fixed
    (recurs : ∀ z : TimeGroup G, (∀ t, Commute z t) →
      ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
        ∀ x : V, Tendsto (fun n => (V).ρ (z ^ k n) x) atTop (𝓝 x))
    (v : (d → ℂ) →ₗ[ℂ] V) :
    ∃ A, Drill atTop m s c v (fun _ : ℕ => 1) A := by
  obtain ⟨z,hz,cz⟩ := shift (G := G)
  obtain ⟨k,hk,tk⟩ := recurs z⁻¹ (fun t => (cz t).symm.inv_left)
  obtain ⟨r,A,a⟩ := h.drill_of_correctors hz hk (fun _ => 1)
    (fun _ t => Commute.one_right t)
    (fun y => (tk y).congr fun _ => ((V).ρ_one _).symm) v
  exact ⟨_,a⟩

end Ballroom
end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
