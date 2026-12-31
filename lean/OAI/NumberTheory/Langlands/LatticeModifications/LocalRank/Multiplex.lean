module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.CommonCoupon
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Coupons
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Unary
import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Combine

/-!
# Multiplex the coupons over all slots
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
open Filter FieldSetup

private lemma divide (D : Badges) (ne : D.Nonempty) :
    (∃ k, D.slots = {k}) ∨ ∃ A B : Badges,
      CatWords A B D ∧ Disjoint A.slots B.slots ∧ A.Nonempty ∧ B.Nonempty := by
  obtain ⟨a,ha⟩ := ne
  let p := fun b : Badge => b.slot = a.slot
  by_cases one : ∀ b ∈ D, p b
  · left
    refine ⟨a.slot, Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr
      (Finset.mem_image_of_mem _ ha))⟩
    intro i hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_singleton.mpr (one b hb)
  right
  push Not at one
  obtain ⟨b,hb,hp⟩ := one
  refine ⟨D.filter p, D.filter (fun b => ¬ p b),
    ⟨Finset.disjoint_filter_filter_not _ _ _, Finset.filter_union_filter_not_eq _ _⟩,
    ?_, ⟨a, Finset.mem_filter.mpr ⟨ha,rfl⟩⟩, ⟨b, Finset.mem_filter.mpr ⟨hb,hp⟩⟩⟩
  rw [Finset.disjoint_left]
  intro i hi hj
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hj
  exact (Finset.mem_filter.mp hy).2 (e.trans (Finset.mem_filter.mp hx).2)

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

theorem multiplex (cc : CommonCoupon f l) (cw : CommonWings f l)
    (rig : f.Rigorous)
    (op : ∀ (y : S.QuakeShape) s, IsOpen {t | Ordered p y s t})
    (ahead : ∀ q : l.Quake, q.Ahead) :
    ∃ J, AllCoupons f l J := by
  by_cases ne : Nonempty f.Single
  swap
  · exact ⟨⟨fun _ => 1, fun _ => zero_lt_one⟩, fun h => (ne h).elim⟩
  obtain ⟨J,coupons⟩ := coupons_unary cc cw ne op ahead
  refine ⟨J,?_⟩
  intro _ y I r U D b rv hD hr hs j small
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases divide D hD with ⟨k,hk⟩|div
    · exact coupons rv hr hs hk small
    have get {A B : Badges} (h : CatWords A B D) (d : Disjoint A.slots B.slots)
        (an : A.Nonempty) (bn : B.Nonempty) : b.Ready U A ∧ Coupons f b U A j := by
      have sub : A.slots ⊆ Badges.slots D := Finset.image_subset_image h.left
      have proper : A ⊂ D := by
        obtain ⟨x,hx⟩ := bn
        exact ⟨h.left, fun e => Finset.disjoint_left.mp h.disj (e (h.right hx)) hx⟩
      have ar : b.Ready U A := by
        intro k hk
        have ready := hr _ (sub hk)
        refine ⟨?_, ready.depths, ready.centered⟩
        rw [Station.Fast, ← h.slotLeft d hk]
        exact ready.fast
      exact ⟨ar, ih A proper (rv.region h.left (fun _ hk => (h.slotLeft d hk).symm)) an ar
        (fun k hk => hs k (sub hk)) (fun k hk => small k (sub hk))⟩
    obtain ⟨A,B,h,d,an,bn⟩ := div
    obtain ⟨ar,ac⟩ := get h d an bn
    obtain ⟨br,bc⟩ := get h.symm d.symm bn an
    exact fun {_} => Coupons.combine h d rig ar br hr ac bc

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
