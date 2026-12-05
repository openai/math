module
public import OAI.Yamabe.Clutching.CharacteristicForms
public import OAI.Yamabe.Manifolds.Bundle.Curvature
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Orientation.Standard

namespace OAI

/-!
# Charge insertion

A realized clutch `g` of weight `q` on Euclidean four-space has a smooth
connection agreeing with the pure gauge `g⁻¹ dg` outside an arbitrarily
small ball, zero near the center, and charge `q`. Realized clutches
multiply, adding the weights, by nesting two insertions at disjoint
radial scales.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Clutching.Normalize

open Manifolds Monopole Set Filter Topology MeasureTheory
open scoped Yamabe.NormedInstances

section
venue X E4

/-- Trivial bundle. -/
abbrev trivB (X : Type) : Bundle X AdjointGaugeGroup := 1

/-- Change of potential by a frame on the trivial bundle. -/
abbrev act (g : X → AdjointGaugeGroup) (A : Connection X AdjointGaugeGroup) := (trivB X).potential g A

variable {A B : Connection X AdjointGaugeGroup} {g h : X → AdjointGaugeGroup} {x : X}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem act_congr (g : X → AdjointGaugeGroup) (hab : A x = B x) :
    act g A x = act g B x :=
  Bundle.potentialWithin_congr_right hab

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem act_one (A : Connection X AdjointGaugeGroup) : act 1 A = A :=
  Bundle.one_potentialWithin_one

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem act_mul (hg : SmoothWithin ⊤ g univ x) (hh : SmoothWithin ⊤ h univ x)
    (A : Connection X AdjointGaugeGroup) :
    act (g * h) A x = act h (act g A) x := by
  unfold act Bundle.potential Bundle.potentialWithin
  rw [mul_inv_rev]
  exact (Bundle.gaugeWithin_gaugeWithin (mem_univ x) uniqueDiffOnLeaves_univ Bundle.regularWithin_one Bundle.regularWithin_one Bundle.regularWithin_one
    (Bundle.smoothFrameWithin_one.mpr (hg.ginv.of_le le_top)).smoothBundleMapWithin
    (Bundle.smoothFrameWithin_one.mpr (hh.ginv.of_le le_top)).smoothBundleMapWithin A).symm

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem smooth_zero (x : X) : (trivB X).SmoothConnectionWithin ⊤ 0 univ x :=
    Bundle.smoothConnectionWithin_one_zero

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem smooth_act (hg : SmoothWithin ⊤ g univ x) (hA : (trivB X).SmoothConnectionWithin ⊤ A univ x) :
    (trivB X).SmoothConnectionWithin ⊤ (act g A) univ x :=
  Bundle.smoothConnectionWithin_one_iff.mpr
    (hA.potentialWithin (mem_univ x) uniqueDiffOnLeaves_univ Bundle.regularWithin_one (Bundle.smoothFrameWithin_one.mpr (hg.of_le le_top)))

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem chernWeil_act (hg : SmoothWithin ⊤ g univ x)
    (hA : (trivB X).SmoothConnectionWithin ⊤ A univ x) (i : Node) :
    chernWeil 1 (act g A) i x = chernWeil 1 A i x :=
  chernWeilWithin_potW (mem_univ x) uniqueDiffOnLeaves_univ Bundle.regularWithin_one (Bundle.smoothFrameWithin_one.mpr (hg.of_le le_top))
    (hA.of_le le_top) i

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem chernWeil_triv_zero (x : X) (i : Node) : chernWeil 1 0 i x = 0 :=
  chernWeilWithin_zero_of_curvW_zero (by simp) i

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem smooth_congr {P : Bundle X AdjointGaugeGroup} (h : A =ᶠ[𝓝 x] B)
    (hB : P.SmoothConnectionWithin ⊤ B univ x) :
    P.SmoothConnectionWithin ⊤ A univ x :=
  hB.congr_of_eventuallyEq (mem_univ x) (by simpa only [nhdsWithin_univ] using h)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem chernWeil_congr {P : Bundle X AdjointGaugeGroup} (h : A =ᶠ[𝓝 x] B) (i : Node) :
    chernWeil P A i x = chernWeil P B i x := by
  unfold chernWeil chernWeilWithin
  rw [Bundle.curvatureWithin_congr (mem_univ x) (by simpa only [nhdsWithin_univ] using h)]

end

abbrev Potential := Connection E4 AdjointGaugeGroup
abbrev Clutch := E4 → AdjointGaugeGroup
abbrev Weight := Node → ℝ

def density (A : Potential) (i : Node) (x : E4) : ℝ :=
  chernWeil 1 A i x E4.basis

local notation "T" => trivB E4

def Realized (g : Clutch) (q : Weight) : Prop :=
  (∀ x : E4, x ≠ 0 → SmoothWithin ⊤ g univ x) ∧
    ∀ R : ℝ, 0 < R →
      ∃ A : Potential,
        (∀ x, Bundle.SmoothConnectionWithin T ⊤ A univ x) ∧
        A =ᶠ[𝓝 0] 0 ∧
        (∀ x, R < ‖x‖ → A x = act g 0 x) ∧
        (∀ i, Integrable (density A i) ∧
          ∫ x, density A i x = (-8 * Real.pi^2) * q i)

lemma realized_one : Realized 1 0 := by
  refine ⟨fun _ _ => smoothWithin_const, fun R _ => ⟨0, smooth_zero, .rfl, ?_, ?_⟩⟩
  · intro _ _
    rw [act_one]
  · intro i
    have : density 0 i = 0 := by
      ext x
      simp only [density, chernWeil_triv_zero]
      rfl
    simp [this]

lemma Realized.mul {g h : Clutch} {q r : Weight}
    (hg : Realized g q) (hh : Realized h r) :
    Realized (g * h) (q + r) := by
  refine ⟨fun x hx => (hg.1 x hx).gmul (hh.1 x hx), ?_⟩
  intro R hR
  obtain ⟨A, hA, hAz, hAo, hAi⟩ := hg.2 R hR
  obtain ⟨a, ha, haz⟩ := Metric.eventually_nhds_iff.mp hAz
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min ha hR)
  obtain ⟨B, hB, hBz, hBo, hBi⟩ := hh.2 b hb
  let C := act h A - act h 0 + B
  have inner (x : E4) (hx : ‖x‖ < a) : C =ᶠ[𝓝 x] B ∧ A =ᶠ[𝓝 x] 0 := by
    unfold EventuallyEq
    rw [← eventually_and]
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    have hay := haz (y := y) (by simpa using hy)
    exact ⟨by simp only [C, Pi.add_apply, Pi.sub_apply, act_congr h hay, sub_self, zero_add], hay⟩
  have outer (x : E4) (hx : b < ‖x‖) :
      C =ᶠ[𝓝 x] act h A ∧ B =ᶠ[𝓝 x] act h 0 := by
    unfold EventuallyEq
    rw [← eventually_and]
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact ⟨by simp [C, hBo y hy], hBo y hy⟩
  have patch (x : E4) :
      Bundle.SmoothConnectionWithin T ⊤ C univ x ∧ ∀ i, chernWeil 1 C i x = chernWeil 1 A i x + chernWeil 1 B i x := by
    rcases lt_or_ge ‖x‖ a with hx|hx
    · obtain ⟨hc, ha⟩ := inner x hx
      exact ⟨smooth_congr hc (hB x),
        fun i => by rw [chernWeil_congr hc, chernWeil_congr ha, chernWeil_triv_zero, zero_add]⟩
    · obtain ⟨hc, hb⟩ := outer x ((lt_min_iff.mp hb').1.trans_le hx)
      have hhx := hh.1 x (norm_pos_iff.mp (ha.trans_le hx))
      exact ⟨smooth_congr hc (smooth_act hhx (hA x)), fun i => by
        rw [chernWeil_congr hc, chernWeil_congr hb, chernWeil_act hhx (hA x), chernWeil_act hhx (smooth_zero x),
          chernWeil_triv_zero, add_zero]⟩
  refine ⟨C, fun x => (patch x).1,
    (inner 0 (by simpa using ha)).1.trans hBz, ?_, ?_⟩
  · intro x hx
    have hne := norm_pos_iff.mp (hR.trans hx)
    rw [(outer x ((lt_min_iff.mp hb').2.trans hx)).1.self_of_nhds,
      act_congr h (hAo x hx), act_mul (hg.1 x hne) (hh.1 x hne)]
  · intro i
    rw [show density C i = fun x => density A i x + density B i x from funext fun x => by
      unfold density; rw [(patch x).2]; rfl]
    refine ⟨(hAi i).1.add (hBi i).1, ?_⟩
    rw [integral_add (hAi i).1 (hBi i).1, (hAi i).2, (hBi i).2, ← mul_add]; rfl

lemma Realized.zpow {g : Clutch} {q : Weight}
    (h : Realized g q) (hi : Realized g⁻¹ (-q)) (n : ℤ) :
    Realized (g ^ n) (n • q) := by
  induction n using Int.induction_on with
  | zero => simpa using realized_one
  | succ n ih =>
    rw [zpow_add, zpow_one, add_smul, one_smul]
    exact ih.mul h
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg g 1, zpow_one, add_smul, neg_smul (1 : ℤ), one_smul]
    exact ih.mul hi

venue X E4
variable {P : Bundle X AdjointGaugeGroup} {e : E4 → X} {e' : X → E4}
  {f b : X → AdjointGaugeGroup} {g : Clutch} {A : Potential}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private theorem gauge_congr {B C : Connection X AdjointGaugeGroup} {y : X}
    (hP : P.Regular ⊤)
    (hf : P.SmoothFrameWithin ⊤ f univ y)
    (hB : Bundle.SmoothConnectionWithin 1 ⊤ B univ y)
    (h : C =ᶠ[𝓝 y] Bundle.gauge 1 P f B) :
    P.SmoothConnectionWithin ⊤ C univ y ∧ ∀ i, chernWeil P C i y = chernWeil 1 B i y := by
  refine ⟨smooth_congr h ?_, fun i => (chernWeil_congr h i).trans ?_⟩
  · exact hB.gaugeWithin (mem_univ _) uniqueDiffOnLeaves_univ Bundle.regularWithin_one
      (hP.regularWithin.of_le le_top) (hf.smoothBundleMapWithin.of_le le_top)
  · exact chernWeilWithin_gaugeW (mem_univ _) uniqueDiffOnLeaves_univ Bundle.regularWithin_one hP.regularWithin
      (hf.smoothBundleMapWithin.of_le le_top) (hB.of_le le_top) i

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private theorem overlap {y : X}
    (hP : P.Regular ⊤)
    (he : SmoothWithin ⊤ e' univ y)
    (hb : P.SmoothFrameWithin ⊤ b univ y)
    (hg : SmoothWithin ⊤ g univ (e' y))
    (h : (b * (g ∘ e')⁻¹) =ᶠ[𝓝 y] f)
    (hA : A (e' y) = act g 0 (e' y)) :
    Bundle.gauge 1 P b (Connection.pull e' A) y = Bundle.gauge 1 P f 0 y := by
  have h1 : Connection.pull e' A y = Connection.pull e' (act g 0) y := by
    simp only [Connection.pull, Connection.pullWithin_apply, hA]
  have h2 : Connection.pull e' (act g 0) y = Bundle.gauge 1 1 ((g ∘ e')⁻¹) 0 y := by
    have hh := Bundle.potentialWithin_pullWithin (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (he.of_le le_top)
      (mapsTo_univ _ _) (Bundle.smoothFrameWithin_one.mpr (hg.of_le le_top)) 0
    rw [Connection.pullWithin_zero] at hh
    exact hh.symm
  have hu : Bundle.SmoothBundleMapWithin 1 1 1 ((g ∘ e')⁻¹) univ y :=
    (Bundle.smoothFrameWithin_one.mpr ((hg.comp he (mapsTo_univ _ _)).ginv.of_le le_top)).smoothBundleMapWithin
  refine (Bundle.gaugeWithin_congr_right (h1.trans h2)).trans ?_
  refine (Bundle.gaugeWithin_gaugeWithin (mem_univ _) uniqueDiffOnLeaves_univ Bundle.regularWithin_one Bundle.regularWithin_one
    (hP.regularWithin.of_le le_top) hu (hb.smoothBundleMapWithin.of_le le_top) _).trans ?_
  exact Bundle.gaugeWithin_congr (mem_univ _) (by simpa using h) rfl

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private theorem transfer {C : Connection X AdjointGaugeGroup} (x : E4)
    (hei : Function.LeftInverse e' e)
    (he : Smooth ⊤ e) (he' : SmoothWithin ⊤ e' univ (e x))
    (hA : ∀ x, Bundle.SmoothConnectionWithin T ⊤ A univ x) (i : Node)
    (hC : chernWeil P C i (e x) = chernWeil 1 (Connection.pull e' A) i (e x)) :
    pullForm e (chernWeil P C i) x = chernWeil 1 A i x := by
  have eq : chernWeil 1 (Connection.pull e' A) i (e x) = pullForm e' (chernWeil 1 A i) (e x) :=
    chernWeilWithin_pullW (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (he'.of_le le_top)
      (mapsTo_univ _ _) Bundle.regularWithin_one ((hA _).of_le le_top) i
  have d := diff_comp (g := e') (f := e) (x := x) (he'.of_le le_top) ((he x).of_le le_top)
  rw [show e' ∘ e = id from funext hei, diff_id] at d
  unfold pullForm pullFormWithin
  rw [hC, eq]
  ext v
  change chernWeil 1 A i (e' (e x)) (fun j => ((diff e' (e x)) ∘L (diff e x)) (v j)) = _
  rw [hei, ← d]
  rfl

omit [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized
    X] in
/-- Insert the connection in the chart and continue by zero in the
exterior frame. -/
theorem Realized.insert {q : Weight} (hg : Realized g q)
    (hP : P.Regular ⊤)
    (hei : Function.LeftInverse e' e)
    (he : Smooth ⊤ e) (he' : SmoothOn ⊤ e' (range e))
    (hop : IsOpen (range e))
    (hf : P.SmoothFrameOn ⊤ f {e 0}ᶜ)
    (hb : P.SmoothFrameOn ⊤ b (range e))
    (h : ∀ x : E4, x ≠ 0 → b (e x) = f (e x) * g x) :
    ∃ C, P.SmoothConnection ⊤ C ∧
      (∀ y, y ∉ range e → ∀ i, chernWeil P C i y = 0) ∧
      (∀ i, (∫ x, pullForm e (chernWeil P C i) x E4.basis) = (-8 * Real.pi^2) * q i) := by
  classical
  obtain ⟨A, hA, -, ha, hi⟩ := hg.2 1 one_pos
  let inner := Bundle.gauge 1 P b (Connection.pull e' A)
  let outer := Bundle.gauge 1 P f 0
  let C := (range e).piecewise inner outer
  let K := e '' Metric.closedBall 0 1
  have hK : IsClosed K :=
    ((isCompact_closedBall _ _).image he.continuous).isClosed
  have inv {y} (hy : y ∈ range e) : SmoothWithin ⊤ e' univ y :=
    (he' y hy).smoothAt (hop.mem_nhds hy)
  have bfw {y} (hy : y ∈ range e) : P.SmoothFrameWithin ⊤ b univ y := hb.smoothFrameAt (hop.mem_nhds hy)
  have high {x : E4} (hx : e x ∉ K) : 1 < ‖x‖ :=
    lt_of_not_ge fun h => hx ⟨x, by simpa using h, rfl⟩
  have ne {x : E4} (hx : e x ∉ K) : x ≠ 0 := norm_pos_iff.mp (one_pos.trans (high hx))
  have agree {y} (hyK : y ∉ K) : C y = outer y := by
    by_cases hy : y ∈ range e
    · rw [show C y = inner y from ite_eq_left hy]
      refine overlap (g := g) hP (inv hy) (bfw hy) ?_ ?_ ?_
      · obtain ⟨x, rfl⟩ := hy
        rw [hei]
        exact hg.1 x (ne hyK)
      · filter_upwards [hop.mem_nhds hy, hK.isOpen_compl.mem_nhds hyK] with z hz hzK
        obtain ⟨x, rfl⟩ := hz
        change b (e x) * (g (e' (e x)))⁻¹ = _
        rw [hei, h x (ne hzK), mul_inv_cancel_right]
      · obtain ⟨x, rfl⟩ := hy
        rw [hei]
        exact ha x (high hyK)
    · exact ite_eq_right hy
  have inside {y} (hy : y ∈ range e) :
      P.SmoothConnectionWithin ⊤ C univ y ∧ ∀ i, chernWeil P C i y = chernWeil 1 (Connection.pull e' A) i y := by
    refine gauge_congr hP (bfw hy) ?_ ?_
    · exact (hA _).pullWithin (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ ((inv hy).of_le le_top)
        (mapsTo_univ _ _) Bundle.regularWithin_one
    · filter_upwards [hop.mem_nhds hy] with z hz
      exact ite_eq_left hz
  have outside {y} (hy : y ∉ range e) :
      P.SmoothConnectionWithin ⊤ C univ y ∧ ∀ i, chernWeil P C i y = chernWeil 1 0 i y := by
    have hyK : y ∉ K := fun h => hy (image_subset_range _ _ h)
    have hy0 : y ≠ e 0 := fun h => hy ⟨_, h.symm⟩
    refine gauge_congr hP (hf.smoothFrameAt (isOpen_ne.mem_nhds hy0)) (smooth_zero y) ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hyK] with z hz
    exact agree hz
  refine ⟨C, ?_, fun y hy i => ((outside hy).2 i).trans (chernWeil_triv_zero y i), ?_⟩
  · intro y
    by_cases hy : y ∈ range e
    · exact (inside hy).1
    · exact (outside hy).1
  · intro i
    have eq : pullForm e (chernWeil P C i) = chernWeil 1 A i := by
      funext x
      exact transfer x hei he (inv (mem_range_self _)) hA i ((inside (mem_range_self _)).2 i)
    rw [eq]
    exact (hi i).2

end Yamabe.Clutching.Normalize

end

end OAI
