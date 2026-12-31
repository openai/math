module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Coax
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.AudibleMap

/-!
# Compatibility law for cylindrical arrows

Only the target frames are new. Input an actor through level k+1 and the
two target presentations, and specify the desired target actor through k.
The compatibility rule asks that it extend one digit higher,
still riveting with the input and taking one presentation to the other.

This determines it uniquely, and is preserved under composition,
base change, and lowering. Thus, whenever solutions exist,
they supply compatibility (including coherently between charts
of differing levels).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}

variable {F H : R.Alg} {k l : ℕ∞} {q : S.inputs F} {q' : r.dst.inputs F}

def Pitch (r : S.Rattle) (q' : r.dst.inputs F) (a : S.Actor (k+1) F)
    (y z : r.dst.atlas (k+1) F) (b : r.dst.Actor k F) : Prop :=
  ∃ v, r.Rivets a v ∧ Haul q' y z v ∧ Actor.lower le_self_add v = b

namespace Pitch

variable {y z : r.dst.atlas (k+1) F} {a : S.Actor (k+1) F} {b : r.dst.Actor k F}

lemma unique {b' : r.dst.Actor k F} (h : r.Pitch q' a y z b) (h' : r.Pitch q' a y z b')
    (ha : a.Fits q) (eq : r.Matches q q') :
    b = b' := by
  obtain ⟨v,g,t,rfl⟩ := h
  obtain ⟨w,g',t',rfl⟩ := h'
  exact unique_rivets ha t.fits eq t'.fits g g'
    (x := (1 : S.Matrices _)) rfl t.act t'.act le_rfl

lemma one : r.Pitch q' 1 y y 1 :=
  ⟨1, .one, ⟨Actor.fits_one _,Actor.Fits.act_one ..⟩,map_one _⟩

lemma comp {w a' b'} (h : r.Pitch q' a y z b) (h' : r.Pitch q' a' z w b') :
    r.Pitch q' (a'*a) y w (b'*b) := by
  obtain ⟨v,g,t,rfl⟩ := h
  obtain ⟨v',g',t',rfl⟩ := h'
  exact ⟨_,g'.mul g,t'.mul t,map_mul ..⟩

lemma map (h : r.Pitch q' a y z b) (f : F ⟶ H) :
    r.Pitch (r.dst.inputs.map f q') (Actor.map f a)
      ((r.dst.atlas _).map f y) ((r.dst.atlas _).map f z) (Actor.map f b) := by
  obtain ⟨v,g,t,rfl⟩ := h
  exact ⟨_,g.map f,t.map f,Actor.lower_map ..⟩

lemma lower (h : r.Pitch q' a y z b) (i : l ≤ k) :
    let j : l+1 ≤ k+1 := add_le_add_left i _
    r.Pitch q' (Actor.lower j a)
      ((r.dst.forget j).app y) ((r.dst.forget j).app z) (Actor.lower i b) := by
  obtain ⟨v,g,t,rfl⟩ := h
  exact ⟨_,g.lower _,t.lower _,by rw [Actor.lower_lower,Actor.lower_lower]⟩

lemma rivets (h : r.Pitch q' a y z b) :
    r.Rivets (Actor.lower le_self_add a) b := by
  obtain ⟨_,g,-,rfl⟩ := h
  exact g.lower _

lemma haul (h : r.Pitch q' a y z b) :
    Haul q' ((r.dst.forget le_self_add).app y) ((r.dst.forget le_self_add).app z) b := by
  obtain ⟨_,-,t,rfl⟩ := h
  exact t.lower _

end Pitch
variable {T : Trait S} {T' : Trait r.dst} {m : ℕ} {M : Model (Layer.plain S m) T}

lemma Coax.Tuned.pitch {c : r.Coax M} {e : k+1 ≤ m}
    (t : c.Tuned T' _ e) (a : c.g.arr F) :
    r.Pitch (T'.input.app (c.t.app a.left)) (Actor.lower e a.val.actor)
      ((r.dst.forget e).app (c.y.app a.left))
      ((r.dst.forget e).app (c.y.app a.right)) (t.send le_rfl a) :=
  ⟨_, (t.sounds a).choose_spec.1, (t.sounds a).choose_spec.2, rfl⟩

def Coax.Along (c d : r.Coax M) (T' : Trait r.dst) (k : ℕ∞) (e : k ≤ m) : Prop :=
  ∀ ⦃F : _⦄ (x : c.U F) (y : d.U F) (a : M.gd.arr F),
    M.gd.src.app a = c.src.app x → M.gd.tgt.app a = d.src.app y →
    ∃ v, r.Rivets (Actor.lower e a.actor) v ∧ Haul (T'.input.app (c.t.app x))
      ((r.dst.forget e).app (c.y.app x)) ((r.dst.forget e).app (d.y.app y)) v

lemma Coax.Along.exists_pitch {c d : r.Coax M} {e : k+1 ≤ m}
    (h : c.Along d T' _ e) (x : c.U F) (y : d.U F) (a : M.gd.arr F)
    (hx : M.gd.src.app a = c.src.app x) (hy : M.gd.tgt.app a = d.src.app y) :
    ∃ b, r.Pitch (T'.input.app (c.t.app x)) (Actor.lower e a.actor)
      ((r.dst.forget e).app (c.y.app x)) ((r.dst.forget e).app (d.y.app y)) b := by
  obtain ⟨_,g,t⟩ := h x y a hx hy
  exact ⟨_,_,g,t,rfl⟩

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
