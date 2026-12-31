module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.OrbitLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Tint
public import OAI.NumberTheory.Langlands.FundamentalCurve.TangentLaw

/-! A place with a tangent map to the axis. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}


open WireSys.SubRightAct

structure Lens (L : T.Level) (v : B.R.Place) where
  f : v.Eval → L.Pt
  cont : Continuous f
  read (e X) : f e X = e.slope ((realizer L).c X) 0

variable {v w : B.R.Place}

namespace Lens

def Fits (A : Lens L v) (V : Set L.Pt) : Prop :=
  v.rawLaw.map A.f = (eta L).restrict V

lemma Fits.weight {A : Lens L v} {V} (h : A.Fits V) :
    ENNReal.ofReal v.weight = eta L V := by
  rw [← Measure.restrict_apply_univ, ← (show v.rawLaw.map _ = _ from h),
    Measure.map_apply A.cont.measurable MeasurableSet.univ, preimage_univ, v.rawLaw_univ]

lemma Fits.range [Grid L] {A : Lens L v} {V} (h : A.Fits V) (c : Cell V) :
    range A.f = closure V := by
  have pass (s) (hs : IsOpen s) :
      v.rawLaw (A.f ⁻¹' s) = eta L (s ∩ V) := by
    rw [← Measure.map_apply A.cont.measurable hs.measurableSet,
      show v.rawLaw.map A.f = _ from h, Measure.restrict_apply hs.measurableSet]
  apply Subset.antisymm
  · rintro _ ⟨e,rfl⟩
    rw [mem_closure_iff]
    intro s hs he
    have p := (hs.preimage A.cont).measure_pos v.rawLaw ⟨e,he⟩
    rw [pass s hs] at p
    exact nonempty_of_measure_ne_zero p.ne'
  · have k := (isCompact_range A.cont).isClosed
    refine closure_minimal ?_ k
    intro x hx
    by_contra t
    have p := (k.isOpen_compl.inter c.isOpen).measure_pos (eta L) ⟨x,t,hx⟩
    rw [← pass _ k.isOpen_compl] at p
    obtain ⟨e,h'⟩ := nonempty_of_measure_ne_zero p.ne'
    exact h' ⟨e,rfl⟩

variable [HavePointCore]

lemma measure_ext {μ ν : Measure L.Pt}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.InnerRegular] [ν.InnerRegular]
    (h : ∀ X, (∫ x, x X ∂μ) = ∫ x, x X ∂ν) : μ = ν := by
  let : MeasurableSpace L.D.Spec := borel _
  let : BorelSpace L.D.Spec := ⟨rfl⟩
  have c : Continuous (Pt.toPoint (D := L.D)) := Pt.continuous_toPoint
  have e : MeasurableEmbedding (Pt.toPoint (D := L.D)) :=
    Pt.embedding.measurableEmbedding
  have : (μ.map Pt.toPoint).InnerRegular := .map_of_continuous c
  have : (ν.map Pt.toPoint).InnerRegular := .map_of_continuous c
  refine e.map_injective (Point.measure_ext fun X => ?_)
  rw [e.integral_map, e.integral_map]
  exact h X

variable [SlopeTensor B.R]

lemma symmetric (A : Lens L v) (D : Lens L w) :
    (v.tintLaw w).map A.f = (w.tintLaw v).map D.f := by
  have : ((v.tintLaw w).map A.f).InnerRegular := .map_of_continuous A.cont
  have : ((w.tintLaw v).map D.f).InnerRegular := .map_of_continuous D.cont
  refine measure_ext (fun X => ?_)
  rw [integral_map A.cont.measurable.aemeasurable (Pt.continuous_apply X).aestronglyMeasurable,
    integral_map D.cont.measurable.aemeasurable (Pt.continuous_apply X).aestronglyMeasurable,
    v.tint_integral, w.tint_integral]
  simp only [A.read, D.read]
  exact v.lap_integral w _

lemma nested (A : Lens L v) (D : Lens L w) (h : v.lock 1 ≤ w.lock 1) :
    w.rawLaw.map D.f ≤ v.rawLaw.map A.f := by
  rw [← w.tint_full _ h, symmetric D A]
  exact Measure.map_mono (v.tint_le w) A.cont.measurable

variable {A : Lens L v} {D : Lens L w} {V U : Set L.Pt}

lemma Fits.interior (av : A.Fits V) (du : D.Fits U) (u : IsOpen U) (k : U ⊆ V)
    (h : v.lock 1 ≤ w.lock 1) {e} (he : A.f e ∈ U) : v.lap w e = 1 := by
  unfold Fits at av du
  refine v.lap_one_on w (u.preimage A.cont) ?_ he
  rw [← Measure.map_apply A.cont.measurable u.measurableSet,
    ← Measure.map_apply A.cont.measurable u.measurableSet, symmetric A D, w.tint_full _ h,
    av, du, Measure.restrict_eq_self _ k, Measure.restrict_eq_self _ Subset.rfl]

lemma Fits.coprime [TotalOnKit B.R] (av : A.Fits V) (du : D.Fits U)
    (m : MeasurableSet V) (d : Disjoint V U) : v.Coprime w := by
  unfold Fits at av du
  let μ := (w.tintLaw v).map D.f
  have a : μ ≤ (eta L).restrict V := by
    rw [← av]
    exact (symmetric D A).le.trans (Measure.map_mono (v.tint_le w) A.cont.measurable)
  have b : μ ≤ (eta L).restrict U :=
    du ▸ Measure.map_mono (w.tint_le v) D.cont.measurable
  have z : μ univ = 0 := by
    rw [← measure_add_measure_compl m]
    exact le_antisymm ((add_le_add (b V) (a Vᶜ)).trans
      (by rw [Measure.restrict_apply m, Measure.restrict_apply m.compl, d.inter_eq]; simp)) bot_le
  rw [show μ = _ from rfl, Measure.map_apply D.cont.measurable MeasurableSet.univ] at z
  exact w.coprime_of_no_tint v z

end Lens

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
