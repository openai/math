module

public import OAI.NumberTheory.Langlands.LatticeModifications.Agrees
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Transfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tail

/-!
# Actors at a meromorphic tune
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Shape _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}

namespace Shape.Changes

variable {B : Type} [NormedCommRing B]

structure Pole (a : S.Changes B) (r : ℝ) : Prop where
  src (i j) : ((a i).1 j).1.Pole r
  dst (i j) : ((a i).1 j).2.Pole r
  close (i) : (a i).2.Pole r

structure Agrees (a b : S.Changes B) (δ : ℝ) : Prop where
  src (i j) : ((a i).1 j).1.Agrees ((b i).1 j).1 δ
  dst (i j) : ((a i).1 j).2.Agrees ((b i).1 j).2 δ
  close (i) : (a i).2.Agrees (b i).2 δ

end Shape.Changes

namespace Scene.MerTune

abbrev Transfer (x y : C.MerTune Q) (a : S.Changes Q.WB) : Prop :=
  Shape.Transfer x y a

variable {x y : C.MerTune Q} {a b : S.Changes Q.WB} {r s δ : ℝ}

lemma Transfer.unique (h : x.Transfer y a) (k : x.Transfer y b) : a = b :=
  Shape.Transfer.unique MF.ofWB_injective h k

lemma Size.post (hx : x.Size r) (i j) : ((x i).post j).Pole r := by
  rw [Tags.Framed.post_eq_tail,← add_zero r]
  exact (hx.tail ⟨i,j⟩).mul (Step.pole_diag _ _)

lemma Transfer.pole (h : x.Transfer y a) (hx : x.Size r) (hy : y.Size s) :
    a.Pole (s+r) := by
  constructor
  · intro i j
    rw [← Gauge.pole_ofWB,h.src]
    exact (hy.tail ⟨i,j⟩).inv.mul (hx.tail ⟨i,j⟩)
  · intro i j
    rw [← Gauge.pole_ofWB,h.dst]
    exact (hy.post i j).inv.mul (hx.post i j)
  · intro i
    rw [← Gauge.pole_ofWB,h.close]
    exact (hy.close i).inv.mul (hx.close i)

variable {C' : Scene S F} {x' y' : C'.MerTune Q}

lemma Agrees.tag_mer (h : x.Agrees x' δ) (i : S.Panel) :
    ‖(C.overTag Q i).mer - (C'.overTag Q i).mer‖ ≤ Real.exp (-δ) := by
  have eq (t : Tag R.p F.K) : Q.incl.wb t.mer = (Q.tag t).mer := by rw [Tag.mer,Q.incl.wb_of]; rfl
  rw [show C.overTag Q i = Q.tag (C.tag i) from rfl,
    show C'.overTag Q i = Q.tag (C'.tag i) from rfl, ← eq, ← eq, ← map_sub]
  exact (Q.incl.wb_bound _).trans (h.tag i)

lemma Agrees.post (h : x.Agrees x' δ) (hx : x.Size r) (i j) :
    ((x i).post j).Agrees ((x' i).post j) (δ-r) := by
  rw [Tags.Framed.post_eq_tail,Tags.Framed.post_eq_tail]
  exact (h.tail ⟨i,j⟩).mul (Step.agrees_diag _ (h.tag_mer _)) (hx.tail ⟨i,j⟩)
    (Step.pole_diag _ _) (by linarith [hx.nonneg]) (by linarith)

lemma Transfer.agrees (h : x.Transfer y a) (k : x'.Transfer y' b)
    (hx : x.Agrees x' δ) (hy : y.Agrees y' δ)
    (px : x'.Size r) (py : y.Size s) : a.Agrees b (δ-r-s) := by
  have h₁ : δ-r-s + r ≤ δ := by linarith [py.nonneg]
  have h₂ : δ-r-s + s ≤ δ := by linarith [px.nonneg]
  constructor
  · intro i j
    rw [← Gauge.agrees_ofWB,h.src,k.src]
    exact (hy.tail ⟨i,j⟩).inv.mul (hx.tail ⟨i,j⟩) (py.tail _).inv (px.tail _) h₁ h₂
  · intro i j
    rw [← Gauge.agrees_ofWB,h.dst,k.dst]
    exact (hy.post py i j).inv.mul (hx.symm.post px i j).symm
      (py.post i j).inv (px.post i j) (by linarith) (by linarith)
  · intro i
    rw [← Gauge.agrees_ofWB,h.close,k.close]
    exact (hy.close i).inv.mul (hx.close i) (py.close i).inv (px.close i) h₁ h₂

end Scene.MerTune

namespace Scene.Path

open AlgebraicGeometry.Langlands

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

lemma transfer (x : C.Path A) (z) {v : C.Tune F.osc}
    (hv : v.toFramed.strings = x.strings z) :
    ∃ a, (x.evalTune z).Transfer v.mer a :=
  Shape.Transfer.of_string MF.ofWB_injective (fun i => by
    rw [evalTune, ← x.match_strings, ← hv]
    exact (Tags.Framed.map_string _ _).symm)

end Scene.Path
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
