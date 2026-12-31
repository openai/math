module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Trunk
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe

/-!
# Crate projectivity and transport to fringe
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n d : ℕ} {X Y : Space k} {A : CommAlgCat.{0} k} [PerfectRing A p]

variable (p k n) (a : ℕ)

lemma Crate.partition :
    OpenPartition (fun i : Fin (a*n+1) => Cell.inclusion p k n a i.val) where
  openImm _ := Cell.openImm ..
  cover x := by
    obtain ⟨i,e⟩ := bound x
    exact ⟨i,by rw [Cell.range]; exact e⟩
  uniq {i j x y} e := by
    have h := Set.mem_range_self (f := ptMap (Cell.inclusion p k n a i.val)) x
    have g := Set.mem_range_self (f := ptMap (Cell.inclusion p k n a j.val)) y
    rw [Cell.range,Set.mem_ofPred] at h g
    rw [e,g] at h
    omega

lemma shift : Nonempty ((lat.fringe p k n a).space ≅ Crate p k n (a+a)) := by
  let i := (lat.fringe p k n a).ι
  let j := Crate.ι p k n (a+a)
  let s := lat.shrink p k n (a:ℤ)
  let t := lat.shrink p k n (-(a:ℤ))
  have hs : s ≫ t = 𝟙 _ := by rw [← lat.shrink_add, neg_add_cancel, lat.shrink_zero]
  have ht : t ≫ s = 𝟙 _ := by rw [← lat.shrink_add, add_neg_cancel, lat.shrink_zero]
  have : ∃ f, f ≫ j = i ≫ s := by
    refine Crate.lift (i ≫ s) (fun x => x.property.forward) ?_
    intro A x
    rw [Nat.cast_add,shrinkBy_add]
    exact shrinkBy_mono _ x.property.backward
  obtain ⟨f,hf⟩ := this
  have : ∃ g, g ≫ i = j ≫ t := by
    refine ⟨(lat.fringe p k n a).lift (j ≫ t) ?_,rfl⟩
    intro A x
    change Within a (shrinkBy (-(a:ℤ)) (j.app x)) _
    constructor
    · rw [← shrinkBy_add,add_neg_cancel,shrinkBy_zero]
      exact Crate.below x
    · rw [← shrinkBy_le_iff,← shrinkBy_add, ← Nat.cast_add]
      exact Crate.above x
  obtain ⟨g,hg⟩ := this
  refine ⟨⟨f,g,?_,?_⟩⟩
  · rw [← cancel_mono i,Category.assoc,hg,← Category.assoc,hf,Category.assoc,hs]
    rfl
  · rw [← cancel_mono j,Category.assoc,hf,← Category.assoc,hg,Category.assoc,ht]
    rfl

variable [IsAlgClosed k] [ChartedAPI k] [AmpleAPI] [Grass.API] [DropAPI p k]

lemma Crate.props : PerfectQP (Crate p k n a) ∧ UniversallyClosed (Crate p k n a).toPt := by
  have := ZeroCast.charP k p
  have h := partition p k n a
  have c (d) := (cell_star p k n d a).props
  have u : UniversallyClosed (Crate p k n a).toPt := partition_uc h (fun i => (c i.val).2)
  exact ⟨partition_pqp p h (fun i => (c i.val).1) u,u⟩

theorem law : FringeLaw p k n where
  pqp a := PerfectQP.of_iso (shift p k n a).some (Crate.props ..).1
  uc a :=
    (ClosedImm.of_isIso (shift p k n a).some.hom).universallyClosed.comp (Crate.props ..).2

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
