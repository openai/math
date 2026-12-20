module

public import OAI.NumberTheory.RankCircuits.PF.Germ

/-!
# Separation

Linearize the germ using an invariant mean. Realize that value
on cold representatives by a positive expectation, and find a
positive expectation witnessing the warm comparison as well.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]
 [NumberField K]

structure Moment (S : Scene) (K : Type) [Field K] [NumberField K] where
  H : Bag S K →+ ℝ
  scale (x : Bag S K) (r : Factor) : H (x.scale r) = H x
  diff (x y : Bag S K) {b : ℝ}
    (h : ∀ p : (cold K).Rep S 0, (cold K).profile p x - (cold K).profile p y ≤ b) :
    H x - H y ≤ b
  compare (s : Finset (FinPlace K)) (y : Bag S K) (z : Place K → Bag S K) {b : ℝ}
    (h : ∀ p : Sky S K, ∑ w ∈ spots s, (report p w y - report p w (z w)) ≤ b) :
    ∑ w ∈ spots s, (H y - H ((z w).returned w)) ≤ b

namespace Atlas
variable [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry] (M : Atlas S)

def changeBy (y x : Bag S K) := M.germ (x+y) - M.germ x

lemma bounded_change (y : Bag S K) : Mean.Bounded (M.changeBy y) := by
  obtain ⟨b,hb⟩ := Air.bounded y .base
  refine ⟨b,fun x => abs_sub_le_iff.mpr
    ⟨M.germ_diff _ _ (fun p => ?_),M.germ_diff _ _ (fun p => ?_)⟩⟩
    <;> rw [map_add] <;> cash [hb p]


include M in
lemma moment : Nonempty (Moment S K) := by
  obtain ⟨E,hE⟩ := Mean.invariant (I := Bag S K)
  let H : Bag S K →+ ℝ := {
    toFun y := E.avg (M.changeBy y)
    map_zero' := by
      rw [show M.changeBy (0 : Bag S K) = fun _ => 0 from funext fun x => by simp [changeBy], E.const]
    map_add' := by
      intro y z
      rw [← hE _ (M.bounded_change z) y,← E.add]
      congr 1
      funext x
      simp only [changeBy,← add_assoc]; ring }
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x r
    exact congrArg E.avg (funext fun y => by rw [changeBy,changeBy,M.germ_scale])
  · intro x y b h
    change E.avg _ - E.avg _ ≤ _
    rw [← E.sub]
    refine E.le_const ((M.bounded_change x).sub (M.bounded_change y)) (fun z => ?_)
    rw [changeBy,changeBy,sub_sub_sub_cancel_right]
    refine M.germ_diff _ _ fun p => ?_
    rw [map_add,map_add,add_sub_add_left_eq_sub]
    exact h p
  · intro s y z b h
    simp only [H,AddMonoidHom.coe_mk,ZeroHom.coe_mk,← E.sub]
    rw [← E.sum]
    refine E.le_const (Mean.Bounded.sum (fun _ _ => (M.bounded_change _).sub (M.bounded_change _)))
      (fun x => ?_)
    simpa only [changeBy,sub_sub_sub_cancel_right] using M.germ_warm x y s z h

end Atlas


namespace Moment
variable (m : Moment S K)

lemma base_mean :
    ∃ E : Mean ((cold K).Rep S 0),
      ∀ x, E.avg (fun p => (cold K).profile p x) = m.H x := by
  let val (x : Bag S K) p := (cold K).profile (S:=S) (c:=0) p x
  let test x y p := val x p - val y p - (m.H x - m.H y)
  obtain ⟨E,hE⟩ := Mean.exists_by_tests (fun f => ∃ x y, f = test x y)
    ⟨0,0,by ext; simp [test]⟩
    (by
      rintro _ _ ⟨x,y,rfl⟩ ⟨u,v,rfl⟩
      refine ⟨x+u,y+v,?_⟩
      funext p
      simp only [test,val,map_add,Pi.add_apply]; ring)
    (by
      rintro _ ⟨x,y,rfl⟩ b hb
      cash [m.diff x y (fun p => sub_le_iff_le_add.mp (hb p))])
  have h x y : m.H x - m.H y ≤ E.avg (val x) - E.avg (val y) := by
    have hv (x) : Mean.Bounded (val x) := Air.bounded x .base
    have g := hE _ ⟨x,y,rfl⟩ (((hv x).sub (hv y)).sub (.const _))
    unfold test at g
    rwa [E.sub,E.sub,E.const,sub_nonneg] at g
  refine ⟨E, fun x => ?_⟩
  have a := h 0 x
  have b := h x 0
  simp only [val,map_zero,E.const] at a b
  cash


def test (s : Finset (FinPlace K)) (y : Bag S K) (z : Place K → Bag S K)
    (p : Sky S K) :=
  ∑ w ∈ spots s, ((report p w y - report p w (z w)) -
    (m.H y - m.H ((z w).returned w)))

lemma test_mono {s t : Finset (FinPlace K)} (h : s ⊆ t) (y : Bag S K) (z : Place K → Bag S K) :
    ∃ z', m.test s y z = m.test t y z' := by
  classical
  refine ⟨fun w => if w ∈ spots s then z w else y, ?_⟩
  have hs : spots s ⊆ spots t := by
    rintro (_|v)
    · simp
    · simp only [spots_fin]; exact (h ·)
  funext p
  simp only [test]
  refine Eq.trans ?_ (Finset.sum_subset hs ?_)
  · exact Finset.sum_congr rfl fun w hw => by rw [ite_eq_left hw]
  · intro w _ hw
    rw [ite_eq_right hw]
    cases w
    · simp at hw
    · simp [Bag.returned,compRate,Bag.zero_pay]

lemma test_sup (s y z) (b : ℝ) (h : ∀ p, m.test s y z p ≤ b) : 0 ≤ b := by
  simp only [test] at h
  have e := m.compare s y z (fun p => sub_le_iff_le_add.mp (by
    rw [← Finset.sum_sub_distrib]; exact h p))
  cash



lemma test_bounded (s y z) : Mean.Bounded (m.test s y z) := by
  have h (w : Place K) x : Mean.Bounded (fun p : Sky S K => report p w x) :=
    (Air.bounded x (.place w zero_lt_one)).comp (fun p : Sky S K => p w)
  unfold test
  exact Mean.Bounded.sum fun w _ => ((h w _).sub (h w _)).sub (.const _)

lemma sky_nonneg : ∃ E : Mean (Sky S K), ∀ s y z, 0 ≤ E.avg (m.test s y z) := by
  classical
  obtain ⟨E,hE⟩ := Mean.exists_by_tests (fun f => ∃ s y z, f = m.test s y z)
    ⟨∅,0,fun _ => 0, by funext; simp [test,Bag.returned,Bag.pay_empty]⟩
    (by
      rintro _ _ ⟨s,y,z,rfl⟩ ⟨t,u,v,rfl⟩
      obtain ⟨z',hz⟩ := m.test_mono (show s ⊆ s ∪ t from Finset.subset_union_left) y z
      obtain ⟨v',hv⟩ := m.test_mono (show t ⊆ s ∪ t from Finset.subset_union_right) u v
      rw [hz,hv]
      refine ⟨s ∪ t,y+u,z'+v',?_⟩
      funext p
      simp only [test,Pi.add_apply,map_add,Bag.returned,Bag.pay_add,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (by rintro _ ⟨s,y,z,rfl⟩; exact m.test_sup s y z)
  exact ⟨E,fun s y z => hE _ ⟨_,_,_,rfl⟩ (m.test_bounded s y z)⟩


def paid (E : Mean (Sky S K)) (w : Place K) (x : Bag S K) :=
  E.avg (fun p => report p w x)

lemma seek : ∃ E : Mean (Sky S K),
    (∀ w x, paid E w x ≤ m.H (x.returned w)) ∧
    (∀ y s, 0 ≤ ∑ w ∈ spots s, (paid E w y - m.H y)) := by
  classical
  obtain ⟨E,hE⟩ := m.sky_nonneg
  refine ⟨E, fun w x => ?_, fun y s => ?_⟩
  · obtain ⟨s,hs⟩ : ∃ s, w ∈ spots s := by
      cases w
      case arch => exact ⟨∅,by simp⟩
      case fin v => exact ⟨{v},by simp⟩
    let z u := if u = w then x else 0
    have h : m.test s 0 z = fun p => m.H (x.returned w) - report p w x := by
      funext p
      unfold test
      rw [Finset.sum_eq_single_of_mem w hs]
      · simp only [z,ite_true,map_zero]; ring
      · intro u _ hu
        simp [z,hu,Bag.returned,Bag.pay_empty]
    have g := hE s 0 z
    rwa [h,E.sub,E.const,sub_nonneg] at g
  · have g := hE s y (fun _ => 0)
    unfold test at g
    simp only [Bag.returned,Bag.pay_empty,map_zero,sub_zero] at g
    simpa only [paid,E.sum,E.sub,E.const] using g


include m in
lemma formula : Nonempty (Formula S K) := by
  obtain ⟨D,hD⟩ := m.base_mean
  obtain ⟨E,hE,pf⟩ := m.seek
  let W (w : Place K) := E.map (fun p => p w)
  let M : Means S K := ⟨arch0 K,D,fun v => W (.fin v),fun σ => W (.arch σ)⟩
  have c u : M.c u = m.H {u} := by
    rw [← hD]
    simp only [Air.profile_one]
    rfl
  have f u v : M.f u v = paid E (.fin v) {u} := by
    simp only [paid,report,Air.profile_one]
    rfl
  have a u σ : M.a u σ = paid E (.arch σ) {u} := by
    simp only [paid,report,Air.profile_one]
    rfl
  refine ⟨M,fun u v => ?_,fun u σ => ?_,fun u s => ?_, fun u r hr => ?_⟩
  · rw [f,c]
    simpa only [Bag.returned,compRate,Bag.zero_pay] using hE (.fin v) {u}
  · rw [a,c]
    simpa only [Bag.returned,compRate,Bag.pay,id_eq,Multiset.map_singleton] using hE (.arch σ) {u}
  · have h := pf {u} s
    rw [sum_spots] at h
    simp only [Finset.sum_sub_distrib] at h
    simp only [f,c,a,Finset.sum_sub_distrib]
    cash
  · rw [c,c]
    simpa only [Bag.scale,Multiset.map_singleton] using m.scale {u} ⟨r,hr⟩

end Moment
end OAI.NumberTheory.RankCircuits.PF
