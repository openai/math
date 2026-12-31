module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rattle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

/-!
# Tying two strings along an adjacent move
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Profile.Tip

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]

structure Tied (t : P.Tip) {C : Tags P A R} {D : Tags t.dst A R}
    (x : C.String) (y : D.String) : Prop where
  lat : ∀ j : P.Vertex, t.Keeps j → x.lat j = y.lat (t.vertex j)
  aux : x.aux = y.aux

variable {t : P.Tip} {C : Tags P A R} {D : Tags t.dst A R} {x : C.String} {y : D.String}

lemma tied_symm : t.symm.Tied y x ↔ t.Tied x y :=
  ⟨fun h => ⟨fun j hj => (h.lat (t.vertex j) ((t.symm_keeps _).mpr hj)).symm, h.aux.symm⟩,
   fun h => ⟨fun j hj => (h.lat (t.symm.vertex j) ((t.symm_keeps _).mp hj)).symm, h.aux.symm⟩⟩

lemma Tied.symm (h : t.Tied x y) : t.symm.Tied y x := tied_symm.mpr h

end Profile.Tip

namespace Wall.Shape.Rattle

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (r : S.Rattle)

def Agrees (C : Scene S F) (D : Scene r.dst F) : Prop :=
  ∀ k, C.tag k = D.tag (r.perm k)

def Open (C : Scene S F) : Prop :=
  ∀ i a (h : (r.tip i).info = some a),
    ¬ Associated (C.tag (r.left h)).α (C.tag (r.right h)).α

variable {C : Scene S F} {D : Scene r.dst F}

def Tied (x : C.Strings) (y : D.Strings) : Prop :=
  ∀ i, (r.tip i).Tied (x i) (y i)

variable {r} {x : C.Strings} {y : D.Strings}

lemma tied_symm : r.symm.Tied y x ↔ r.Tied x y :=
  forall_congr' fun _ => Profile.Tip.tied_symm

lemma Tied.symm (h : r.Tied x y) : r.symm.Tied y x := tied_symm.mpr h

lemma Agrees.symm (h : r.Agrees C D) : r.symm.Agrees D C := by
  intro k
  rw [h, symm_perm, Equiv.apply_symm_apply]

lemma agrees_symm : r.symm.Agrees D C ↔ r.Agrees C D :=
  ⟨fun h k => by
    rw [h,symm_perm,Equiv.symm_apply_apply], Agrees.symm⟩

lemma Agrees.open_symm (h : r.Agrees C D) : r.symm.Open D ↔ r.Open C := by
  constructor
  · intro hd i a e
    rw [h,h,perm_left,perm_right]
    exact fun h => hd _ _ _ h.symm
  · intro hc i a e
    change Option.map TipData.symm _ = _ at e
    obtain ⟨b,g,rfl⟩ := Option.map_eq_some_iff.mp e
    have h0 := hc i b g
    rw [h,h,perm_left,perm_right] at h0
    exact fun h => h0 h.symm

end Wall.Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications
