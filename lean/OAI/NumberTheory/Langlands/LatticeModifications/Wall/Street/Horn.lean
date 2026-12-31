module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Recital

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic Polygon
variable {c : S.Center} {A : R.Alg}

abbrev toneData (c : S.Center) (x : S.atlas 1 A) : c.profile.VertexData A :=
  VertexData.map (R.res₁ A) (x c.i)

lemma horn (a : (S.gd 1).arr A)
    (s t : Stave c.profile c.a A)
    (hs : s.x = toneData c a.src)
    (ht : t.x = toneData c ((S.gd 1).tgt.app a))
    (brow : ∀ b, (t.brow b).val *
      (S.vertexCoin c.i (b.val.vertex 0) b.val.factor).mat a = (s.brow b).val) :
    Solo c a s t := by
  let g (v) := Gauge.map (R.res₁ A) ((S.vertexLead c.i v).act a.actor)
  let src (j : c.profile.Panel) := Gauge.map (R.res₁ A) ((S.srcLead c.i j).act a.actor)
  have step (k) : t.x.input k * src (.inl k) = g k.castSucc * s.x.input k := by
    rw [ht,hs]
    have e := congrArg (Gauge.map (R.res₁ A)) (S.pass_before c.i (.inl k) a.fits a.src)
    rw [map_mul,map_mul] at e
    exact e.symm
  have rel : Input.Related 0 s.x.input t.x.input g := by
    intro k
    refine ⟨src (.inl k),?_,step k⟩
    have e : R.res₁ A (R.tag 1 0) = 0 := by
      simp [Ground.tag]
      exact ZeroCast.eq_zero ..
    rw [← e]
    exact ((Changes.Fit.actor a.fits c.i).edge (.inl k)).across.map (R.res₁ _)
  have leaf (b : c.a.Block) (i : b.val.Edge) :=
    s.leaf_rel t rel b (Units.ext (brow b)) i.castSucc
  refine ⟨brow,?_,?_,?_⟩
  · intro b i h
    have e := leaf b i
    rw [vertex_castSucc,ite_eq_left h] at e
    have m : (t.x.input (b.val.edge i) b.val.factor).val *
        (S.pane c.i (.inl (b.val.edge i)) b.val.factor).src.mat a =
      (g (b.val.edge i).castSucc b.val.factor).val *
        (s.x.input (b.val.edge i) b.val.factor).val :=
      congrArg Units.val (congrFun (step _) _)
    rw [Stave.beat,Stave.beat,mul_assoc,m,← mul_assoc,e]
  · intro b i h
    have e := leaf b i
    rw [vertex_castSucc,ite_eq_right (Bool.eq_false_iff.mp h)] at e
    exact e
  · intro i
    rw [ht,hs]
    have e := S.pass_before c.i (.inr i) a.fits a.src
    rw [show (S.prevLead c.i (.inr i)).act a.actor = 1 from rfl,one_mul] at e
    have u := congrArg (R.redMat ()) e.symm
    rw [map_mul] at u
    exact u

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
