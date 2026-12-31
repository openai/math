module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Mesh
public import OAI.NumberTheory.Langlands.DG.AtV
public import OAI.NumberTheory.Langlands.DG.Chain.Homology
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Atlas.Pull
import OAI.NumberTheory.Langlands.DG.SwapDiag
import OAI.NumberTheory.Langlands.DG.ArrowDisk

/-!
# Assemble a chord subobject from local squares
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false
open CategoryTheory DG

variable {D : DGCat}

lemma diagram_atlas (x : Diag shape D) : (atlas x).diagram = x := by
  have h : (atlas x).tau = x.tau :=
    co_ext (fun i => ((atlas x).v_eq i).trans (val_v x i).symm)
      (fun s => (atlas x).u_eq s) (fun s => (atlas x).w_eq s)
  exact Diag.ext rfl fun a => heq_of_eq (congrArg (fun t => Shape.val t a) h)

variable (P : I → {X Y : D.Obj} → (X ⟶ Y) → Prop)

private lemma arr_row {K : Shape} (n : Diag DG.arrow (K ⤇ D)) (t : K.Obj) :
    (((vert D t).post DG.arrow).obj n).arr = atV n.arr t :=
  (vert D t).post_arm n arrow.arrow_gen

private lemma extract' (n : Diag DG.arrow (shape ⤇ D))
    (h : ∀ t, P t (((vert D t).post DG.arrow).obj n).arr) :
    ∃ y, ∃ f : y ⟶ n.ob true, ∀ t, P t (atV f t) := by
  refine ⟨_, n.arr, fun t => ?_⟩
  exact (congrArg (P t) (arr_row n t)).mp (h t)

private lemma extract (m : Diag shape (DG.arrow ⤇ D))
    (h : ∀ t, P t (m.ob t).arr) :
    ∃ y, ∃ f : y ⟶ ((vert D (K := DG.arrow) true).post shape).obj m, ∀ t, P t (atV f t) := by
  rw [← vert_swap]
  refine extract' P ((swapDiag shape DG.arrow D).obj m) (fun t => ?_)
  have e : ((vert D t).post _).obj ((swapDiag shape DG.arrow D).obj m) = m.ob t :=
    congrArg (fun F => Strict.obj F m) (post_vert_swap _ _ _ _)
  exact (congrArg (fun x => P t x.arr) e).mpr (h t)

private lemma tug (u : I → Diag DG.arrow D) :
    Atlas.SurjNeg (vert D (K := DG.arrow) true) u := by
  intro i j b hb
  obtain ⟨x, hx, -, h, -⟩ := arrow.hom_make (u := u i) (v := u j)
    (Deg.zero _ _) hb (Deg.zero _ _)
  exact ⟨x, hx, h⟩

private lemma grab {A B C E : D.Obj} {f : A ⟶ B} {g : C ⟶ E} (u : B ⟶ E)
    (s : ∃ v, f ≫ u = v ≫ g) :
    ∃ h : arrow.mk f ⟶ arrow.mk g, (vert D (K := DG.arrow) true).h.map h = u := by
  obtain ⟨v, e⟩ := s
  obtain ⟨h, -, k⟩ := arrow.full (arrow.mk f) (arrow.mk g) v (u) (by
    rw [arrow.mk_arr, arrow.mk_arr]
    exact e)
  exact ⟨h, k⟩

variable [Stable D]

private lemma give {A B C E : D.Obj} (f : A ⟶ B) (g : C ⟶ E)
    (k : ∀ ⦃Z⦄ (h : E ⟶ Z), D.Tri g h → Subsingleton ((D.hom A Z).H (-1))) :
    (@(vert D (K := DG.arrow) true).map (arrow.mk f) (arrow.mk g)).DiskLift (-1) := by
  let c := D.cone (arrow.mk g).arrZ
  have t : D.Tri (arrow.mk g).arr (D.π c.i) := c.tri
  exact arrow.disk_target c (k (D.π c.i)
    ((congrArg (fun u => D.Tri u (D.π c.i)) (arrow.mk_arr g)).mp t))

/-- Arrows piece together inside `x` if on short segments the square can
be filled and the first negative group into the quotient vanishes. -/
lemma shuttle (x : Diag shape D) (d : Mesh)
    {A : I → D.Obj} (f : ∀ t, A t ⟶ x.ob t)
    (sq : ∀ s, d.near s → ∃ v, f s.l ≫ step x s = v ≫ f s.r)
    (gap : ∀ s, d.near s → ∀ ⦃Z⦄ (h : x.ob s.r ⟶ Z), D.Tri (f s.r) h →
        Subsingleton ((D.hom (A s.l) Z).H (-1)))
    (h : ∀ t, P t (f t)) :
    ∃ y, ∃ u : y ⟶ x, ∀ t, P t (atV u t) := by
  let l := fun t => arrow.mk (f t)
  obtain ⟨q, e⟩ := Atlas.lift (vert D (K := DG.arrow) true) (X := l) (atlas x) d (tug l)
    (fun s ds => grab (step x s) (sq s ds))
    (fun s ds => give _ _ (gap s ds))
  have z := extract P q.diagram (fun t =>
    (congrArg (P t) (arrow.mk_arr (f t))).mpr (h t))
  rwa [e, diagram_atlas] at z

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
