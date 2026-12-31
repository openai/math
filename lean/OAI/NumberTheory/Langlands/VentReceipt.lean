module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Lamp
import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Shaped.Cost
import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Lamp.LampStage

/-!
# Receipt bound for single-script assays
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame
open _root_.MeasureTheory Filter
open scoped RealInnerProductSpace

private lemma rates_zero {I V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : UFrame I} {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) {f : V → ∀ i, Ω i → ℝ}
    (h : ∀ᶠ i in U.f, ∀ x y, f x i y = 0) :
    U.Rates μ f (fun _ _ => 0) := by
  have hz (w : U.Spot μ) x : w.eval (f x) = 0 := by
    apply w.eval_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [w.fst.eventually h] using fun _ hi => (hi x _).symm
  exact {
    tame := fun x => (Tame.const 0).congr
      (h.mono fun _ hi => .of_forall fun y => (hi x y).symm)
    rates := Tame.const 0
    concave := fun w x => by
      simp only [hz]; exact concaveOn_const _ (convex_univ)
    deriv := fun w x => by
      simp only [hz, w.eval_eq (g := fun _ _ => (0 : V)) tendsto_const_nhds, inner_zero_left]
      exact hasDerivAt_const _ _
  }

end OAI.NumberTheory.Langlands.UFrame

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vent

open Analysis.Langlands

open BlochKato Assay Lab EN _root_.MeasureTheory Filter TimeGroup
open scoped Topology RealInnerProductSpace

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : Surface G} {E : Engine B} {A : Lab finiteKit}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def emptyFan : Fan := ⟨∅, ∅, by simp⟩

private lemma noPrime : IsEmpty emptyFan.primes := ⟨fun p => Finset.notMem_empty _ p.prop⟩
attribute [local instance] noPrime

private def tilts {L : Lottery} : Tilts G emptyFan L A := fun _ p => isEmptyElim p

private lemma allows (P : Plan E.remote A) : E.Allows P tilts where
  good p hp := isEmptyElim (⟨p,hp⟩ : emptyFan.primes)
  valid _ p := isEmptyElim p

private def sensor {L : Lottery} (f : Age G) : Pickup G emptyFan L :=
  ⟨f, fun _ p => isEmptyElim p⟩

private lemma sensor_valid {L : Lottery} {f : Age G} (hf : B.score.Test f) :
    (sensor f).Valid B (tilts (A := A) (L := L)) where
  test := hf
  meas _ p := isEmptyElim p
  bounded := ⟨0, fun _ p => isEmptyElim p⟩
  supported _ p := isEmptyElim p

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
private lemma net (L : Lamp E A V) : E.net L.pad.plan tilts = L.pay := by
  simp [Engine.net, Tilts.bill, Lamp.cost_pay]

private lemma earning (L : Lamp E A V) (x : V) (f : Age G) :
    L.log.signal B 0 (sensor f) x - (sensor (L := L.pad.plan.both) f).charge B / 2 =
      L.earning x f := by
  simp [Logbook.signal, Pickup.read, Pickup.charge, sensor, Lamp.earning, Age.Score.Q]

end


attribute [local instance] noPrime

variable {I V : Type} {G : I → Type}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    {B : ∀ i, Surface (G i)} {A : I → Lab finiteKit}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : UFrame I} {E : ∀ i, Engine (B i)}
    {L : ∀ i, Lamp (E i) (A i) V}
    {S : Scene}

namespace Shaped

lemma records (h : Shaped U L S) :
    Records U E (fun i => (L i).pad) (fun i => (L i).chart) (fun i => (L i).log) S where
  fits := ⟨_, h.valid.choose_spec.mono fun _ hi => hi.fits⟩
  rel := by
    simp only [Lamp.pt]
    exact h.rates
  axis j k q := UFrame.rates_zero _
    (h.valid.choose_spec.mono fun i hi x z => by rw [hi.Jaxis, hi.Jaxis, sub_self])

variable [∀ i, SecondCountableTopology (G i)] [∀ i, T2Space (G i)]
    [FiniteDimensional ℝ V] [Law] [Criterion]

/-- Receipt bound. With zero log gradients in basis directions and one
uniformly K-bounded test per direction, phasewise calibration `Shaped`
precludes positive revenue. -/
theorem receipt (h : Shaped U L S)
    {α : Type} [Fintype α] (b : OrthonormalBasis α ℝ V)
    (hz : ∀ k j, ∀ᶠ i in U.f, (L i).log.ordinary k (b j) = 0)
    (f : α → ∀ i, Age (G i))
    (hf : ∀ j, ∃ C, ∀ᶠ i in U.f,
      (B i).score.Test (f j i) ∧ S.KBound (B i) C (f j i))
    (r : ℝ) (hr : ∀ᶠ i in U.f,
      r ≤ (L i).pay + ∑ j, (L i).earning (b j) (f j i)) :
    r ≤ 0 := by
  obtain ⟨_,hl⟩ := h.loaded
  have ht := Eventually.of_forall (f := U.f) (fun i => allows (L i).pad.plan)
  obtain ⟨⟨g,hp,hg⟩,hticket⟩ := Criterion.records
    (hl.sound.mono fun _ h => h.toCoreLaw) hl.valid h.records
  have hzero k j : ⟪g k, b j⟫ = 0 :=
    tendsto_nhds_unique ((hg k (b j)).congr' (hz k j)) tendsto_const_nhds
  have : g = fun _ => 0 := by
    funext k
    rw [← b.sum_repr (g k)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [b.repr_apply_apply, real_inner_comm, hzero, zero_smul]
  subst g
  replace hticket := hticket ht (D := fun _ => 0) (fun _ q => isEmptyElim q)

  choose C hC using hf
  have he j := hticket (fun i => sensor (f j i)) ((hC j).mono fun _ hi => sensor_valid hi.1)
    ⟨0, .of_forall fun _ _ p => isEmptyElim p⟩ ⟨C j, (hC j).mono fun _ hi => hi.2⟩ (b j)
  obtain ⟨_,a,htube,hb⟩ := hl.revenue hp ht b he (v := r) (fun _ hr' => hr.mono fun i hi => by
    rw [net]
    simp only [earning]
    exact le_trans hr'.le hi)
  exact hb.trans ((min_le_left ..).trans (h.profit htube))

end Shaped
end OAI.NumberTheory.Langlands.GaloisReciprocity.Vent
