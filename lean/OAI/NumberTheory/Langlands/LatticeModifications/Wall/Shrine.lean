module

public import OAI.NumberTheory.Langlands.Axis
public import OAI.NumberTheory.Langlands.AG.GD.Roof
public import OAI.NumberTheory.Langlands.AG.GD.Discrete

/-!
# Shrine rectifier interface

At a unary shape, the single-slot piece has an invariant map to a proper stage
(the `shrine`). The Cairn assertion: this map admits a section as a roof of
groupoids; and after advancing ages, lowering the piece factors exactly via
this roof, with explicit lift on the nose.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space



section
variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X}
def shrine_record (f : X ⟶ Y) (h : G.src ≫ f = G.tgt ≫ f) :
    G.Map (GD.discrete _) f where
  arr := G.src ≫ f
  src _ := rfl
  tgt x := congrArg (·.app x) h
  comp a b e := congrArg f.app (G.src_comp a b e)

lemma shrine_recorded {H : GD Y} {f : X ⟶ Y} (F : G.Map H f)
    {g : Y ⟶ Z} (h : H.src ≫ g = H.tgt ≫ g) :
    G.src ≫ f ≫ g = G.tgt ≫ f ≫ g := by
  ext1 A x
  exact (congrArg g.app (F.src x)).symm.trans
    ((congrArg (·.app (F.arr.app x)) h).trans (congrArg g.app (F.tgt x)))

lemma shrine_records {f : X ⟶ Y} {g : X ⟶ Z}
    (hf : G.src ≫ f = G.tgt ≫ f) (hg : G.src ≫ g = G.tgt ≫ g) :
    G.src ≫ prod.lift f g = G.tgt ≫ prod.lift f g := by
  ext1 A x; exact Prod.ext (congrArg (·.app x) hf) (congrArg (·.app x) hg)
end

abbrev Shape.shrine {R : Roster} (S : Shape R) (i : R.I) (a : ℕ) :=
  (S.coreSub a i).space ×ₛ S.auxiliary

namespace Eon.Valid
variable {R : Roster} {S : Shape R} {a : ℕ} {q q' q'' : Eon}
variable (h : q.Valid S a) (h' : q'.Valid S a) (e : q ≤ q') (i : R.I)

abbrev assigned (h : q.Valid S a) (i : R.I) : h.piece i ⟶ S.shrine i a :=
  prod.lift (pb.fst .. ≫ pb.snd ..) (pb.snd .. ≫ S.run h.fits ≫ prod.snd)

def assignedMap (h : q.Valid S a) (i : R.I) :
    (h.ppAct i).gd.Map (GD.discrete _) (h.assigned i) :=
  shrine_record _ (shrine_records (shrine_recorded (h.sideMap i) rfl)
    (shrine_recorded (h.ppAct i).map (shrine_recorded (S.runMap h.fits) rfl)))

@[reassoc (attr := simp)]
lemma lower_assigned : h.lower h' e i ≫ h.assigned i = h'.assigned i := by
  unfold assigned
  apply prod.hom_ext
  · rw [Category.assoc,prod.lift_fst,prod.lift_fst,lower_fst_assoc]
    rfl
  · rw [Category.assoc,prod.lift_snd,prod.lift_snd,lower_snd_assoc,
      ← Category.assoc (S.forget _), ← S.cross_run h.fits h'.fits (m_le e) (l_le e)]
    rfl

structure Cairn (h : q.Valid S a) (h' : q'.Valid S a) (e : q ≤ q') (i : R.I) where
  r : GD.Roof (GD.discrete (S.shrine i a)) (h.ppAct i).gd
  zar : ZarSurj r.src
  section_eq : r.tgt ≫ h.assigned i = r.src
  lift : h'.piece i ⟶ r.U
  src : lift ≫ r.src = h'.assigned i
  tgt : lift ≫ r.tgt = h.lower h' e i
  arr : (r.atMap (h'.assignedMap i) lift src).arr = (h.lowerMap h' e i).arr

end Eon.Valid

namespace Shape
variable {R : Roster}

class CairnLaw (S : Shape R) : Prop where
  reach [Subsingleton R.I] {a : ℕ} {q : Eon} (h : q.Valid S a) (i : R.I) :
    ∃ N : ℕ, ∀ {q' : Eon} (h' : q'.Valid S a) (e : q ≤ q'),
      N ≤ q'.t → Nonempty (h.Cairn h' e i)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
