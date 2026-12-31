module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Matrices
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CenterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Cutters

/-! # Cutters on raw matrices -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open Profile Polygon

variable {R : Roster} {S : Shape R} (c : S.Center)
  {A B : Type} [CommRing A] [CommRing B]

def strip (x : S.Matrices A) : Input c.profile.word A :=
  fun i => (x c.i).before (.inl i)

def offcut (x : S.Matrices A) : S.Matrices A :=
  c.unary ((fun j => match j with
    | .inl _ => 1
    | .inr i => (x c.i).before (.inr i)), (x c.i).last)

lemma strip_surj (s : Input c.profile.word A) (g : S.Matrices A) :
    ∃ x : S.Matrices A, c.strip x = s ∧ c.offcut x = c.offcut g :=
  ⟨c.unary ((fun j => match j with | .inl i => s i | .inr j => (g c.i).before (.inr j)),
    (g c.i).last),rfl,rfl⟩

lemma strip_ext {x y : S.Matrices A} (e : c.strip x = c.strip y)
    (g : c.offcut x = c.offcut y) : x = y :=
  c.ext (VertexData.ext (by
    rintro (j|j)
    · exact congrFun e j
    · exact congrArg (fun z => (z c.i).before (.inr j)) g)
    (congrArg (fun z => (z c.i).last) g))

lemma offcut_map (x : S.Matrices A) (f : A →+* B) :
    c.offcut (Matrices.map f x) = Matrices.map f (c.offcut x) :=
  c.ext (VertexData.ext (by rintro (_ | _); exact (map_one (Gauge.map f)).symm; rfl) rfl)

lemma strip_map (x : S.Matrices A) (f : A →+* B) :
    c.strip (Matrices.map f x) = (c.strip x).map f := rfl

def chisel (x : S.Matrices A) : c.a.Cells → A := c.a.cutters (c.strip x)

lemma map_chisel (x : S.Matrices A) (f : A →+* B) (j : c.a.Cells) :
    f (c.chisel x j) = c.chisel (Matrices.map f x) j :=
  c.a.map_cutters f (c.strip x) j

variable {t : S.Panel → A} {a : S.Changes A}

lemma related_act
    (h : a.Fit t) (F : Gauge R.n R.E A →* Gauge R.n R.E A)
    (x : S.Matrices A) (f : A →+* B) (hf : ∀ j, f (t j) = 0) :
    Input.Related 0 (c.strip (Matrices.map f x)) (c.strip (Matrices.map f (h.act F x)))
      (fun j => Gauge.map f (Actors.left F j (h.actor c.i))) := by
  intro i
  let b := h.actor c.i
  refine ⟨Gauge.map f (b.edge (.inl i)).src, ?_, ?_⟩
  · rw [Gauge.matrix_map, Gauge.matrix_map, ← hf ⟨c.i,.inl i⟩]
    exact (b.edge (.inl i)).across.map f
  · rw [c.strip_map, c.strip_map]
    simp only [Input.map, ← map_mul]
    exact congrArg (Gauge.map f)
      (inv_mul_cancel_right (Actors.left F i.castSucc b * c.strip x i) _)

lemma chisel_zero_iff {x y : S.Matrices A} {g}
    (hr : Input.Related 0 (c.strip x) (c.strip y) g) :
    c.chisel y = 0 ↔ c.chisel x = 0 := by
  rw [chisel,chisel,c.a.cutters_iff_test,c.a.cutters_iff_test]
  refine forall_congr' fun b => ?_
  have h := b.val.relates_test hr
  simp only [Gauge.matrix_apply] at h
  simpa using (congrArg (· = 0) h).to_iff

lemma chisel_erase (h : a.Fit t) (F : Gauge R.n R.E A →* Gauge R.n R.E A)
    (x : S.Matrices A) (f : A →+* B) (hf : ∀ j, f (t j) = 0) :
    c.chisel (Matrices.map f (h.act F x)) = 0 ↔ c.chisel (Matrices.map f x) = 0 :=
  c.chisel_zero_iff (c.related_act h F x f hf)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
