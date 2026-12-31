module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Chart
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.RattleRel

/-!
# Exchange on measurement sites
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} (r : S.Rattle)
  {A : Ordnance S} {B : Ordnance r.dst}

/-- The trajectory pairs used to compare the economics of measurements:

* old side A reaches `hi`, new side B reaches `lo`;
* matching scenes with the paired paths;
* actual parameters are the same; tag errors in both precision windows.
-/
def Responds (σ : A.D.Stone → B.D.Stone) (lo : B.Call) (hi : A.Call) : Prop :=
  ∃ (F : FieldOver R.toGround) (t : unitBall F.K) (C : Scene S F) (D : Scene r.dst F)
    (x : C.Framed) (y : D.Framed) (d : A.D.Stone),
    A.Active C t ∧ B.Active D t ∧ r.Agrees C D ∧ r.Tied x.strings y.strings ∧
    lo = ⟨F,t,y.pilot,σ d⟩ ∧ hi = ⟨F,t,x.pilot,d⟩

variable {r} {lo : B.Call} {hi : A.Call}
  {σ : A.D.Stone → B.D.Stone} {τ : B.D.Stone → A.D.Stone}

lemma Responds.symm (h : r.Responds σ lo hi) (inv : Function.LeftInverse τ σ) :
    r.symm.Responds τ hi lo := by
  obtain ⟨F,t,C,D,x,y,d,hc,hd,ag,xy,rfl,rfl⟩ := h
  exact ⟨F,t,D,C,y,x,σ d,hd,hc,ag.symm,xy.symm, by rw [inv],rfl⟩

lemma responds_symm (left : Function.LeftInverse τ σ) (right : Function.RightInverse τ σ) :
    r.symm.Responds τ hi lo ↔ r.Responds σ lo hi := by
  refine ⟨?_, fun h => h.symm left⟩
  rintro ⟨F,t,D,C,y,x,e,hd,hc,ag,yx,rfl,rfl⟩
  exact ⟨F,t,C,D,x,y,τ e,hc,hd,agrees_symm.mp ag,tied_symm.mp yx, by rw [right],rfl⟩

lemma Responds.available (h : r.Responds σ lo hi) : lo.Available ∧ hi.Available := by
  obtain ⟨_,_,_,_,_,_,_,hc,_,_,_,rfl,rfl⟩ := h
  exact ⟨⟨hc.nonzero,hc.small⟩, hc.nonzero,hc.small⟩

variable {F : FieldOver R.toGround} {t : unitBall F.K}
  {C : Scene S F} {D : Scene r.dst F}

lemma Match.active (m : r.Match A B) (ag : r.Agrees C D) (h : A.Active C t) :
    B.Active D t where
  nonzero := h.nonzero
  small := h.small
  depth := h.depth.trans m.depth
  compatible := by
    obtain ⟨e,he⟩ := h.compatible
    refine ⟨e ∘ r.perm.symm, fun j => ?_⟩
    obtain ⟨j,rfl⟩ := r.perm.surjective j
    rw [m.offset, ← ag j, he j]

lemma Match.active_iff (m : r.Match A B) (ag : r.Agrees C D) :
    A.Active C t ↔ B.Active D t := ⟨m.active ag, m.symm.active ag.symm⟩

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
