module

public import OAI.NumberTheory.Langlands.OC.PassStamp
public import OAI.NumberTheory.Langlands.OC.ReductionRoof
public import OAI.NumberTheory.Langlands.OC.Composite.Display.TabletDisplay
import OAI.NumberTheory.Langlands.OC.Mat.BudgetSize
import OAI.NumberTheory.Langlands.OC.BudgetBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-!
# Reduction roof for display slices

Thus window actions pass even if using specified slices rather than
canonical tablets.
-/

@[expose] public section
noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.OC

open ArithmeticIntersections
open scoped Ac

variable {F : LField} (v : Place F)

private lemma effective {s : Scale} {X Y : Space s} {N : Mat X Y F}
    (h : N.Admissible) (hv : (N.atPlace v).AtMost 0) :
    ∃ m, N.Budget m ∧ 0 ≤ m ∧ m.coeff v = 0 ∧ ∀ p, N.Budget p → m ≤ p ⊔ 0 := by
  by_cases hz : ∀ᶠ i in s.U, N i = 0
  · exact ⟨0, (Mat.budget_zero h.grade _).congr (hz.mono fun _ hi => hi.symm),
      le_rfl, Divisor.coeff_zero _,fun _ _ => le_sup_right⟩
  · have he : ∀ᶠ i in s.U, N i ≠ 0 := Ultrafilter.eventually_not.mpr hz
    refine ⟨_,h.budget.mono le_sup_left,le_sup_right,?_,fun _ hp =>
      sup_le_sup ((h.budget_iff he).mp hp) le_rfl⟩
    rw [Divisor.coeff_sup,Divisor.coeff_zero,sup_eq_right.mpr ((h.atMost_iff he v _).mp hv)]

variable {I : Type} {U : UFrame I} {s : I → Scale}

private lemma slices_eff {X Y : Space (Scale.sigma U s)} (x : X.Slice) (y : Y.Slice)
    {N : Mat X Y F} {n : ∀ i, Mat (x.space i) (y.space i) F}
    (hN : N.Admissible) (hn : ∀ i, (n i).Admissible)
    (hv : ∀ i, ((n i).atPlace v).AtMost 0)
    (e : ∀ᶠ i in U.f, x.matrix y N i = n i) :
    ∃ m : ∀ i, Divisor (s i) F,
      (∀ i, (n i).Budget (m i)) ∧ (∀ i, 0 ≤ m i) ∧ (∀ i, (m i).coeff v = 0) ∧
      ∃ c, ∀ᶠ i in U.f, |(m i).deg| ≤ c := by
  choose m b k z least using fun i => effective v (hn i) (hv i)
  obtain ⟨p,hp⟩ := hN
  obtain ⟨_,hs,t⟩ := x.budget y hp
  refine ⟨m,b,k,z,(p ⊔ 0).deg + 1,?_⟩
  filter_upwards [e,t,(hs.sup .zero).degree.eventually_le_const (lt_add_one _)] with i he ht hu
  rw [he] at ht
  have : 0 ≤ (m i).deg := Divisor.deg_zero.symm.trans_le (Divisor.deg_mono (k i))
  rw [abs_of_nonneg this]
  exact (Divisor.deg_mono (least i _ ht)).trans hu

namespace Composite

variable {A : I → Base} {B : Base} (p : Base.Relay U A B) (r : ∀ i, Realization (s i) (A i))

abbrev Panel (X : Wire (Scale.sigma U s)) := Display p.p (fun i => (r i).toData) X

variable [Arith.PairTwistAPI] {X Y : Wire (Scale.sigma U s)}
  (x : Panel p r X) (y : Panel p r Y)

abbrev Display.relayBridge : Arith.Bridge p.p x.raw.source ((realization p r).obj X) :=
  x.bridge (exhausts_full (fun i => (r i).full) U)

variable [AdeleBoxBound] [PathAPI] [WinAPI] (M : Mat X.space Y.space v.Comp)
local notation "nm" => Space.Slice.compMatrix v x.raw.slice y.raw.slice M

theorem Display.relayRoof (a b : ℝ)
    (g : X.space.grade = Y.space.grade) (h : ∀ i, (nm i).AtMost 0) :
    ReductionRoof (fun i => (A i).place F v) (B.place F v) a b
      (x.relayBridge p r) (y.relayBridge p r)
      (fun i => (r i).stageWin v a b (x.raw.stage i) (y.raw.stage i) (nm i))
      ((realization p r).win v a b X Y M) := by
  obtain ⟨N,n,hN,e,good,eq⟩ := Space.Slice.compMatrix_approx v _ _ M g h (-Arith.width a b)
  have hz : -Arith.width a b ≤ 0 := by simp [Arith.width]
  have hv i : ((n i).atPlace v).AtMost 0 := by
    simpa only [neg_sub, sub_add_cancel] using (((good i).2.mono hz).neg.add (h i))
  obtain ⟨m,k,k0,z,c,hc⟩ := slices_eff v _ _ hN (fun i => (good i).1) hv eq
  refine ReductionRoof.of_stamp
    (fun i => (r i).stageStamp v _ _ _ _ (h i) (good i).1 (good i).2)
    ((realization p r).stamp X Y (Space.Slice.assemble_atMost v _ _ M h) hN e)
    ?_
    (fun i => (r i).away (k0 i) (z i)) ⟨c,?_⟩
    (fun i => (x.raw.stage i).budget _ ((r i).good F) (k i))
  · apply (x.genMor y _ hN).congr
    filter_upwards [eq] with i hi
    exact congrArg _ hi
  · filter_upwards [hc] with i hi
    rwa [((r i).good F).twistLaw.deg]

end Composite
end OAI.NumberTheory.Langlands.OC
