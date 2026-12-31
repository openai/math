module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.LocalLawState
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Gluing
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.StateOps
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanIID

/-!
# Reading array laws

Mean identities against arbitrary continuous functions (not only calls).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read

open Set _root_.MeasureTheory

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {E : Experiments D} {I : Type} [Finite I]

def subarray (z : I → ℝ) (s : Set I) (A : Edges D I) (x : A.space)
    (p : {p : Probe D z // p.On s}) :=
  A.read p.val x

/-- `fc:localu:glue` for array laws (`Edges.Good.continuous` on each probe).
Self readings, not included here, are deterministic. -/
theorem glue (o : E.Ordinary) (z : I → ℝ) (hz : ∀ i, 0 < z i)
    (s t : Set I) (h : (s ∩ t).Subsingleton)
    (f : ({p : Probe D z // p.On s} → ℝ) → ℝ)
    (g : ({p : Probe D z // p.On t} → ℝ) → ℝ)
    (cf : Continuous f) (cg : Continuous g) :
    let A := E.atPrice z
    A.mean.expect (fun x => f (subarray z s A x) * g (subarray z t A x)) =
    A.mean.expect (fun x => f (subarray z s A x)) *
    A.mean.expect (fun x => g (subarray z t A x)) := by
  intro A
  have c r : Continuous (subarray z r A) := continuous_pi fun _ => (o.good z hz).continuous _
  have e r x y (m : A.Match r x y) : subarray z r A x = subarray z r A y := by
    funext p
    rw [subarray,subarray,Edges.read,Edges.score,m _ p.property.1 _ p.property.2]
    rfl
  exact Edges.Glue.indep (o.glue z hz) (o.good z hz) h (cf.comp (c s)) (cg.comp (c t))
    (fun _ _ m => congrArg f (e _ _ _ m)) (fun _ _ m => congrArg g (e _ _ _ m))

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Models present the array laws. -/
theorem presents {K : Kernel D G} (h : K.Presents E) (o : E.Ordinary)
    (z : I → ℝ) (hz : ∀ i, 0 < z i) :
    (∀ p : Probe D z, Continuous (K.read p)) ∧
    ∀ f : (Probe D z → ℝ) → ℝ, Continuous f →
      (Haar (I → G)).expect (fun x => f (fun p => K.read p x)) =
      (E.atPrice z).mean.expect (fun x => f (fun p => (E.atPrice z).read p x)) := by
  have c := Kernel.Good.cread ⟨h,o⟩ z hz
  exact ⟨c,fun _ cf => (h.calls z hz).comp c (o.good z hz).continuous cf⟩

omit [Finite I] in
/-- Independent Haar states. -/
theorem independent [T2Space G] (s : Finset I) (f : I → G → ℝ) (cf : ∀ i, Continuous (f i)) :
    (Haar (I → G)).expect (fun x => ∏ i ∈ s, f i (x i)) = ∏ i ∈ s, (Haar G).expect (f i) := by
  have e : (Haar G).iid I = Haar (I → G) := by
    refine haar_of_invariant _ fun a g cg => ?_
    have map := Mean.iid_map (Haar G) (Haar G) (fun i x => a i * x)
      (fun _ => continuous_const.mul continuous_id)
      (fun i => Mean.ext (fun _ c => (Mean.expect_map _ _ _ c).trans (haar_left _ c)))
    calc
      _ = _ := (Mean.expect_map _ (a * ·) (continuous_const.mul continuous_id') cg).symm
      _ = _ := congrArg (·.expect g) map
  rw [← e,Mean.expect_iid_prod _ _ _ cf]

/-- Side condition for all scores, with the corresponding locality input. -/
theorem integrable {U : Set D} {μ : Measure D} (h : LocalOn U μ)
    {f : D → ℝ} (hf : TestOn U f) : Integrable f μ :=
  h.loc.integrable hf

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read
