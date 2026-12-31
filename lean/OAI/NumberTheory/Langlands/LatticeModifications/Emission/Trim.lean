module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Yard

/-!
# Trim the two poses along the common acceleration
-/

@[expose] public noncomputable section
open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Supply Travel
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {D : Depot K}
variable {I : Type} {U : UFrame I} {β : TempoBand U} {S T : Theme I}
variable {x : Years K S} {p : x.Buttons} {y : Years K T} {q : y.Buttons}
  {s : ℕ → ℕ} {g F : Face} {A : S.Patch} {B B' : T.Patch}


lemma Depot.Step.trim {m n t m' n' t' f f' r}
    (l : D.BasicLaw)
    (a : D.Step U y q s g m n t f)
    (b : D.Step U y q s g m' n' t' f')
    (i : y.Incl U q s g m m' r)
    (j : y.Incl U q s g n n' r)
    (k : y.Incl U q s g t t' r) :
    CommSq f (D.incl U y g m m') (D.incl U y g n n') f' := by
  constructor
  have := b.iso
  rw [← cancel_mono (D.incl U y g n' t'), Category.assoc, Category.assoc,
    l.base.incl_comp j b.right, b.eq, l.base.incl_comp i b.left,
    ← l.base.incl_comp a.right k, ← Category.assoc, a.eq,
    l.base.incl_comp a.left k]

namespace Yard

variable [Theme.GrowLaw] {w w' : S.Records → T.Records} {i j : S.Pad U} {r : ℝ}
variable (h : Yard x y β p q s A B B' g F w w' r) (l : D.BasicLaw)
include h l

lemma step {m} (t : A.Tile β g F i j m) :
    CommSq (D.walk y B g F (drawn w i) (drawn w j))
      (D.incl U y g (w i.data) (w' i.data))
      (D.incl U y g (w j.data) (w' j.data))
      (D.walk y B' g F (drawn w' i) (drawn w' j)) :=
  let a := h.left.ground.step l (h.left.tile t)
  let b := h.right.ground.step l (h.right.tile t)
  a.trim l b (h.incl t.src) (h.incl t.tgt)
    ⟨a.left.tgt,b.left.tgt,h.aug (h.left.base.pair t) t.station.works⟩

theorem trim (hi : A.Fits β g F i) (hj : A.Fits β g F j) (ij : i.tempo ≤ j.tempo) :
    CommSq (D.walk y B g F (drawn w i) (drawn w j))
      (D.incl U y g (w i.data) (w' i.data))
      (D.incl U y g (w j.data) (w' j.data))
      (D.walk y B' g F (drawn w' i) (drawn w' j)) := by
  obtain ⟨k,o,_,_,e,_,⟨_,u⟩,⟨_,v⟩,_,t⟩ := h.left.base.canopy hi hj ij
  have s := (h.step l u).horiz_comp (h.step l v)
  have a := h.left.ground.tracks l
  have b := h.right.ground.tracks l
  rw [a.comp (h.left.fits hi) (h.left.fits u.tgt) (h.left.fits v.tgt) u.step.1 v.step.1,
    b.comp (h.right.fits hi) (h.right.fits u.tgt) (h.right.fits v.tgt) u.step.1 v.step.1] at s
  have := b.iso (h.right.fits hj) (h.right.fits t.tgt) e.symm
  constructor
  rw [← cancel_mono (D.walk y B' g F (drawn w' j) (drawn w' o)), Category.assoc,
    Category.assoc, ← (h.step l t).w,
    ← Category.assoc,
    a.comp (h.left.fits hi) (h.left.fits hj) (h.left.fits t.tgt) ij t.step.1,
    b.comp (h.right.fits hi) (h.right.fits hj) (h.right.fits t.tgt) ij t.step.1]
  exact s.w

end Yard
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
