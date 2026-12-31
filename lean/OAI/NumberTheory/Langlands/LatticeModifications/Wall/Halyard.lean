module

public import OAI.NumberTheory.Langlands.AG.GD.Hitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hawse
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Key

/-!
# Removing internal frames

The Yₙ (spooled special fibres) over Rawₙ carry action by Curb(ℓ,n)
for the Zariski cover of Trimℓ, not just by raw arrows.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space Shape GD.Hitch

variable {R : Roster} {S : Shape R} {T : Trait S} {l n : ℕ}

lemma Shape.Fits.nat (k : S.Fits l n) : l ≤ n :=
  ENat.natCast_le_natCast.mp k.le

namespace Model

variable (M : Model (Layer.plain S 1) T) (h : 1 ≤ l) (k : S.Fits l n)
  [S.Tidy] {A : R.Alg}

omit [S.Tidy] in
lemma quay_cart : (M.quayMap h).Cart := (M.bay h).tether_cart

def halyard : (S.curb k).Action (M.quayBay (h.trans k.nat)) :=
  action (S.key k) (M.quay_cart h) (M.hawse_square h k.nat)

lemma halyard_rule (a : (S.curb k).arr A) (x) (e) :
    Lifts (M.quayMap h) (S.key k) (M.hawse h k.nat) (M.quayBay (h.trans k.nat))
      a x ((M.halyard h k).act a x e) :=
  rule _ (M.quay_cart h) (M.hawse_square h k.nat) ..

/-- Agrees with actual Raw-action arrows on Yₙ. -/
lemma halyard_raw {x y} {c : (M.bay (h.trans k.nat)).gd.arr A}
    (v : (M.bay (h.trans k.nat)).gd.Edge c x y) :
    (M.halyard h k).act _ x ((v.push (M.quayMap _)).push (S.widen k)).src = y := by
  have w := (v.push (M.quayMap _)).push (S.widen k)
  apply (M.halyard_rule h k _ _ w.src).unique (M.quay_cart h) (M.hawse_square h k.nat)
  refine ⟨w.tgt,_,v.push (M.hawseMap h k.nat),?_⟩
  rw [← comp_app,hawse_arrow,← comp_app,widen_key]; rfl

lemma halyard_unique {a : (S.curb k).arr A} {x y e}
    (p : Lifts (M.quayMap h) (S.key k) (M.hawse h k.nat) (M.quayBay (h.trans k.nat)) a x y) :
    (M.halyard h k).act a x e = y :=
  (M.halyard_rule h k a x e).unique (M.quay_cart h) (M.hawse_square h k.nat) p

variable {l' n' : ℕ} (k' : S.Fits l' n') (i : l ≤ l') (j : n ≤ n')

/-- Coherent with transitions. -/
lemma halyard_cross :
    (M.halyard (h.trans i) k').Equivariant (M.halyard h k)
      (curbLower k k' (ENat.natCast_le_natCast.mpr i) (ENat.natCast_le_natCast.mpr j))
      (M.hawse (h.trans k.nat) j) := by
  have ov {A} (x : (M.bay ((h.trans i).trans k'.nat)).space A) :=
    congrArg (·.app x) (M.hawse_square (h.trans k.nat) j).w
  refine ⟨ov,?_⟩
  intro A a x e
  apply Eq.symm
  apply M.halyard_unique
  obtain ⟨t,c,u,v⟩ := M.halyard_rule (h.trans i) k' a x e
  refine ⟨?_,(M.hawseMap h i).arr.app c,?_,?_⟩
  · rw [GD.Map.tgt,t]
    exact (ov _).symm
  · have sq (y : (M.bay ((h.trans i).trans k'.nat)).space A) :
        (M.hawse h k.nat).app ((M.hawse (h.trans k.nat) j).app y) =
        (M.hawse h i).app ((M.hawse (h.trans i) k'.nat).app y) :=
      congrArg (·.app y) ((M.hawse_trans h k.nat j).trans (M.hawse_trans h i k'.nat).symm)
    rw [sq,sq]
    exact u.push (M.hawseMap h i)
  · rw [← comp_app,hawse_arrow,← comp_app,cross_key,comp_app,v]; rfl

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
