module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Liquid
import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyBasic
import OAI.NumberTheory.Langlands.Price.IsIntegral.HeartLength

/-!
# Countable test for assembled rows
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Filter Topology
open scoped Ac RankMetric

variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}

lemma Row.Assembled.countable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    {r : Row M C} (a : r.Assembled Ω) :
    ∃ s : Set M, s.Countable ∧ ∀ {Y : C} (f g : r.tgt ⟶ Y),
      (∀ m ∈ s, r.cash m ≫ f = r.cash m ≫ g) → f = g := by
  obtain ⟨K,μ,h⟩ := a
  have d : (⊤ : Sb r.tgt) ∈ closure (Set.range (fun p : Finpartition Ω => (h.leg p).range)) :=
    mem_closure_of_tendsto h.tendsto_leg_range (Eventually.of_forall (fun p => ⟨p,rfl⟩))
  obtain ⟨R,hr,t⟩ := mem_closure_iff_seq_limit.mp d
  choose p ep using hr
  let s := ⋃ n, ((p n).parts : Set M)
  refine ⟨s,Set.countable_iUnion (fun _ => Finset.countable_toSet _), ?_⟩
  intro Y f g eq
  have k : ⊤ ≤ (Mor.ofCat f - Mor.ofCat g).ker := by
    apply le_of_tendsto t
    refine Eventually.of_forall fun n => ?_
    rw [← ep n]
    apply h.leg_range_le
    intro i hi
    rw [Mor.range_le_ker_iff,Mor.seq_sub,sub_eq_zero]
    exact eq i (Set.mem_iUnion.mpr ⟨n,hi⟩)
  refine Mor.ext (f := Mor.ofCat f) (g := Mor.ofCat g) fun x => ?_
  simpa [sub_eq_zero] using k (Sb.mem_top x)


variable {L : Metal} {r : Row M L.C.Obj}

lemma Rich.metal (h : Rich Ω L r) : L.Good := by
  obtain ⟨_,_,_,_,g,_⟩ := h
  exact g.metal

lemma Rich.countable (h : Rich Ω L r) :
    ∃ s : Set M, s.Countable ∧ ∀ {Y} (_ : L.price.Icc 0 0 Y) (f g : r.tgt ⟶ Y),
      (∀ m ∈ s, r.cash m ≫ f = r.cash m ≫ g) → f = g := by
  let := h.metal.integral.iMeasured
  let := h.metal.integral.iMeasured_complete h.metal.complete
  obtain ⟨s,c,t⟩ := (h.assembled h.metal).countable
  refine ⟨s,c,fun {Y} y f g eq => (testHeart_bijective h.pure.2 y).injective (t _ _ (fun m hm => ?_))⟩
  change (testHeart L).map (r.cash m) ≫ _ = (testHeart L).map (r.cash m) ≫ _
  rw [← Functor.map_comp, ← Functor.map_comp, eq m hm]

lemma Rich.selfTest (h : Rich Ω L r) :
    ∃ s : Set M, s.Countable ∧ ∀ f g : r.tgt ⟶ r.tgt,
      (∀ m ∈ s, r.cash m ≫ f = r.cash m ≫ g) → f = g :=
  h.countable.imp fun _ ⟨c,t⟩ => ⟨c,t h.pure.2⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Cache
