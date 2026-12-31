module

public import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
public import OAI.NumberTheory.Langlands.AG.MiniEtaleDiagonal

/-!
# # Comparing open predicates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y Z : Space k}
  {p q : ∀ ⦃A⦄, X A → Prop}

def Window (p : ∀ ⦃A⦄, X A → Prop) : Prop :=
  ∃ S : Set X.Pt, IsOpen S ∧ ∀ ⦃A⦄ (x : X A), p x ↔ ∀ y, point x y ∈ S

lemma Window.all {ι : Type} [Finite ι]
    {p : ι → ∀ ⦃A⦄, X A → Prop} (h : ∀ i, Window (p i)) :
    Window (fun _ x => ∀ i, p i x) := by
  choose S op test using h
  refine ⟨⋂ i, S i, isOpen_iInter_of_finite op, ?_⟩
  intro A x
  simp only [test,Set.mem_iInter]
  exact forall_comm

lemma Window.openImm {s : Subsp X} (h : Window (fun _ x => s.mem x)) : OpenImm s.ι := by
  obtain ⟨S,op,test⟩ := h
  have e : s = X.onSet S := Subsp.ext test
  rw [e]
  exact openImm_onSet op
lemma Window.le [IsAlgClosed k] (cx : Charted X) (hp : Window p) (hq : Window q)
    (h : ∀ x : X (.of k k), p x → q x)
    {A} {x : X A} : p x → q x := by
  obtain ⟨S,op,test⟩ := hp
  obtain ⟨T,op',test'⟩ := hq
  rw [test,test']
  intro yes y
  by_contra no
  have lc : IsLocallyClosed (S ∩ Tᶜ) :=
    op.isLocallyClosed.inter op'.isClosed_compl.isLocallyClosed
  obtain ⟨r,inS,outT⟩ := cx.exists_ratPt lc ⟨_,yes y,no⟩
  have pr := (test r).mpr (fun z => by
    rw [Subsingleton.elim z ⊥]; exact inS)
  exact outT ((test' r).mp (h r pr) ⊥)

lemma Window.eq {a : Y ⟶ Z} (d : OpenImm (diagonal a))
    (f g : X ⟶ Y) (e : f ≫ a = g ≫ a) :
    Window (fun _ x => f.app x = g.app x) := by
  let u := pb.lift f g e
  refine ⟨_, d.isOpen.preimage (continuous_ptMap u), ?_⟩
  intro A x
  simp only [Set.mem_preimage,ptMap_point]
  constructor
  · intro h y
    have lift : (diagonal a).app (f.app x) = u.app x :=
      Subtype.ext (Prod.ext rfl h)
    exact ⟨_,by rw [← lift]; exact ptMap_point ..⟩
  · intro hit
    obtain ⟨y,hy⟩ := d.exists_lift_point (u.app x) hit
    change (u.app x).1.1 = (u.app x).1.2
    rw [← hy]
    rfl
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
