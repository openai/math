module

public import OAI.NumberTheory.Langlands.LocalLaw
import OAI.NumberTheory.Langlands.LocalRecipe.Reader.Read
import OAI.NumberTheory.Langlands.UFrame.SpotRadon

/-!
# Obtaining the law of evaluations

Use the compact space of spots, i.e., essential ultrafilter samples.
Evaluations form the image of this space in the product of reals
(one coordinate per limiting object). The law is given by the Radon
representation of spot means. In particular, it has full support:
positive neighborhoods at any spot reflect sets of non-vanishing
mass at the stages.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter MeasureTheory Depths
open scoped Ac Topology

universe u v

namespace LocalRecipe

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable (R : LocalRecipe U C)

def atSpot (w : U.Spot R.law) : R.Reader where
  v := w.u
  over := w.fst
  sees _ h := w.le_tail h

theorem thick : U.Thick R.law :=
  ⟨1,Eventually.of_forall fun _ => by simp⟩

variable [Serre.Available.{max u v}]

def g (X : R.cat) (i : I) (e : Eval (C i)) := R.scale i e (X.rep i)

theorem tame (X : R.cat) : U.Tame R.law (R.g X) where
  meas := Eventually.of_forall fun i => (R.integrable_scale i _).aestronglyMeasurable
  compact := by
    obtain ⟨b,h⟩ := (R.rep_moderate X).scaleBound
    refine ⟨Set.Icc 0 b,isCompact_Icc, ?_⟩
    exact h.mono fun _ hi => hi.mono fun _ he => ⟨(R.scale ..).nonneg _, he⟩

def spotLaw (w : U.Spot R.law) (X : R.cat) := w.eval (R.g X)

theorem continuous_spotLaw : Continuous R.spotLaw :=
  continuous_pi fun X => (R.tame X).continuous

def Points : Type (max u v) := Set.range R.spotLaw

instance : TopologicalSpace R.Points := by unfold Points; infer_instance
instance : T2Space R.Points := (inferInstance : T2Space (Set.range R.spotLaw))
instance : CompactSpace R.Points :=
  isCompact_iff_compactSpace.mp (isCompact_range R.continuous_spotLaw)
instance : MeasurableSpace R.Points := borel _
instance : BorelSpace R.Points := ⟨rfl⟩

def q : U.Spot R.law → R.Points := Set.rangeFactorization R.spotLaw

theorem surj : Function.Surjective R.q := Set.rangeFactorization_surjective

def reader (x : R.Points) : R.Reader := R.atSpot x.2.choose

theorem coord (x : R.Points) (X : R.cat) :
    (R.reader x).length X = x.1 X := by
  refine Eq.trans ?_ (congrFun x.2.choose_spec X)
  exact tendsto_nhds_unique ((R.reader x).reads X) ((R.tame X).tendsto x.2.choose)

theorem separates (x y : R.Points)
    (h : ∀ X, (R.reader x).length X = (R.reader y).length X) : x = y := by
  simp_rw [coord] at h
  exact Subtype.ext (funext h)

theorem test (X : R.cat) :
    UFrame.SpotTest R.q (fun x => (R.reader x).length X) (R.g X) := by
  simp_rw [coord]
  refine ⟨?_, R.tame X, fun w => (R.tame X).tendsto w⟩
  exact (continuous_apply X).comp continuous_subtype_val

@[instance_reducible]
def toCore (ν : Measure R.Points) [ν.Regular] [IsFiniteMeasure ν]
    (r : UFrame.RepresentsSpots R.q ν) : LocalCore R.cat where
  Ω := R.Points
  μ := ν
  prob := r.prob
  pos := r.openPos R.thick R.surj (by
    intro x y ne
    obtain ⟨X,h⟩ := not_forall.mp (mt (R.separates x y) ne)
    exact ⟨_,_, R.test X,h⟩)
  ev x := (R.reader x).length
  continuous X := (R.test X).continuous
  mean X := tendsto_nhds_unique (r (R.test X)) (R.transfers X)
  torsion X := by obtain ⟨d,h⟩ := R.exists_killed X; exact ⟨d,killed_iff_tau.mp h⟩
  bounded X := by
    obtain ⟨b,h⟩ := Reader.bounded X
    refine ⟨b, fun x t ht => ?_⟩
    rw [Length.sb_tau_ker, mul_comm]
    simpa only [max_eq_left ht] using h (R.reader x) t

theorem exists_law : Nonempty R.Law := by
  obtain ⟨ν, reg, fin, r⟩ := UFrame.exists_representsSpots R.q R.thick
  exact ⟨{
    core := R.toCore ν r
    joint _ X _ h := r (.comp_pi (fun j => R.test (X j)) h)
    products X Y Z h x := (R.reader x).product X Y Z h
    sep := R.separates
    witness x := ⟨R.reader x,(R.reader x).reads⟩
  }⟩

end LocalRecipe

public instance localLimitsKit : LocalLimitsKit.{u,v} where
  exists_law R := R.exists_law

end OAI.NumberTheory.Langlands
