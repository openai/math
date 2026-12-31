module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.IsoAbove
public import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# Graph closure over an open
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] [ChartedAPI k] {X Y : Space k}

lemma isoAbove_of_section {S : Set Y.Pt} {p : X ⟶ Y} {s : (Y.onSet S).space ⟶ X}
    (o : IsOpen S) (c : Charted X) (hp : Separated p)
    (e : s ≫ p = (Y.onSet S).ι)
    (d : ptMap p ⁻¹' S ⊆ closure (Set.range (ptMap s))) :
    IsoAbove p S := by
  let V := X.onSet (ptMap p ⁻¹' S)
  let U := Y.onSet S
  let i := V.lift s (by
    intro A y q
    change point ((s ≫ p).app y) q ∈ S
    rw [e]
    exact y.2 q)
  have v : OpenImm V.ι := openImm_onSet (o.preimage (continuous_ptMap p))
  have di : DenseRange (ptMap i) := by
    intro x
    rw [v.pt.isInducing.closure_eq_preimage_closure_image,← Set.range_comp,← ptMap_comp']
    refine d ?_
    cases x with | point A x p => exact x.2 p
  let q := U.lift (V.ι ≫ p) (fun x => x.2)
  have inv : i ≫ q = 𝟙 _ := (cancel_mono U.ι).mp e
  have eq : q ≫ s = V.ι := hp.ext_dense (c.openImm v).reduced
    (by rw [Category.assoc,e]; rfl) i di
    (by rw [← Category.assoc,inv,Category.id_comp]; rfl)
  intro A y hy
  refine ⟨s.app ⟨y,hy⟩, ?_, ?_⟩
  · exact congrArg (fun f : U.space ⟶ Y => f.app ⟨y,hy⟩) e
  rintro x rfl
  exact congrArg (fun f : V.space ⟶ X => f.app ⟨x,hy⟩) eq.symm

def trace {S : Set Y.Pt} (s : (Y.onSet S).space ⟶ X) : Subsp X :=
  X.red (closure (Set.range (ptMap s)))

lemma trace_spec {S : Set Y.Pt} {s : (Y.onSet S).space ⟶ X} {p : X ⟶ Y}
    (o : IsOpen S) (c : Charted X) (b : Charted Y) (hp : PQPProper p)
    (e : s ≫ p = (Y.onSet S).ι) :
    let T := trace s
    let q := T.ι ≫ p
    Charted T.space ∧ ClosedImm T.ι ∧ PQPProper q ∧ Dense (ptMap q ⁻¹' S) ∧ IsoAbove q S ∧
      ∀ {A} (y : (Y.onSet S).space A), T.mem (s.app y) := by
  intro T q
  have ct : Charted T.space := c.red isClosed_closure.isLocallyClosed
  have cl : ClosedImm T.ι := c.red_closed isClosed_closure
  have hq : PQPProper q := (PQPProper.of_closedImm ct c cl).comp hp
  obtain ⟨i,eq⟩ := (b.openImm (openImm_onSet o)).reduced.exists_red_lift s subset_closure
  have ei : i ≫ q = (Y.onSet S).ι := by
    unfold q; erw [← Category.assoc,eq,e]
  have di : Dense (Set.range (ptMap i)) := by
    intro x
    erw [cl.pt.isInducing.closure_eq_preimage_closure_image,← Set.range_comp,← ptMap_comp',eq]
    exact Set.mem_preimage.mpr ((range_red _).le ⟨x,rfl⟩)
  refine ⟨ct,cl,hq,di.mono ?_,isoAbove_of_section o ct hq.separated ei (fun _ _ => di _),?_⟩
  · rintro _ ⟨x,rfl⟩
    change (ptMap q ∘ ptMap i) x ∈ S
    erw [← ptMap_comp']
    erw [ei]
    exact (range_ptMap_onSet S).le ⟨x,rfl⟩
  intro A y
  rw [← eq]
  exact (i.app y).2

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
