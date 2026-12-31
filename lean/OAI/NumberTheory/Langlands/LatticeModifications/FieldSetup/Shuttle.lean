module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Spin
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Azimuth

/-!
# Turn count as a transport invariant

A shuttle with count k transports whole diagonal strings in the indicated
shape, while turning steps, tags and CM displacement with the same count.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

@[simp] lemma turned_zero (z : S.Timbre p) : turned 0 z = z := by
  funext j
  cases j <;> simp [turned]

lemma turned_add (k k' : S.Leg → ℤ) (z : S.Timbre p) :
    turned (k+k') z = turned k' (turned k z) := by
  funext j
  cases j with
  | inl i => rw [turned,turned,turned,Pi.add_apply,add_comm,Tag.F_add]
  | inr _ => rfl

abbrev QuakeShape.etc (m : S.QuakeShape) (J : S.Leg → Bool) :=
  (m.arr false).eta J

namespace Scope.Quake

open Tori
attribute [local instance] diagLaw

variable {l : S.Scope p} {q r a : l.Quake} {s t u : Bool}

structure Shuttle (k : S.Leg → ℤ) (e : q.String s ≃ r.String t) : Prop where
  tag : r.tag = turned k q.tag
  etc J : r.shape.etc J = fold (q.shape.etc J) l.perm k
  carry {J D D'} (eq : D' = D + disp (q.shape.etc J) l.perm k)
      (hc : l.Fits q.shape (q.shape.etc J) D)
      (hc' : l.Fits r.shape (r.shape.etc J) D') (B d) :
    e ((q.pose hc B d).string s) = (r.pose hc' B d).string t

namespace Shuttle

variable {e : q.String s ≃ r.String t} {e' : r.String t ≃ a.String u}
  {k k' : S.Leg → ℤ} {J : S.Leg → Bool} {D : Cochar S.n S.Emb}

lemma fits (h : Shuttle k e) (hc : l.Fits q.shape (q.shape.etc J) D) :
    l.Fits r.shape (r.shape.etc J) (D + disp (q.shape.etc J) l.perm k) :=
  ⟨fun i => Step.matches_eta (r.shape.rank_one i) _,
    h.etc J ▸ hc.degree.fold k⟩

lemma trans (h : Shuttle k e) (h' : Shuttle k' e') :
    Shuttle (k+k') (e.trans e') where
  tag := by rw [turned_add,h'.tag,h.tag]
  etc J := by rw [fold_add,h'.etc J,h.etc J]
  carry eq hc hc' B d := by
    rw [Equiv.trans_apply,h.carry rfl hc (h.fits hc)]
    exact h'.carry (by rw [eq,disp_add,h.etc,add_assoc]) _ _ _ _

lemma symm (h : Shuttle k e) : Shuttle (-k) e.symm where
  tag := by rw [h.tag,← turned_add,add_neg_cancel,turned_zero]
  etc J := by rw [h.etc,← fold_add,add_neg_cancel,fold_zero]
  carry {J D D'} eq hc hc' B d := by
    rw [Equiv.symm_apply_eq]
    symm
    apply h.carry
    rw [eq, add_assoc,add_comm (disp _ _ _),h.etc J,
      ← disp_add,add_neg_cancel,disp_zero,add_zero]

lemma refl (q : l.Quake) (s) : Shuttle 0 (Equiv.refl (q.String s)) where
  tag := by simp
  etc J := by simp
  carry eq hc hc' B d := by simp at eq;subst eq;rfl

end Shuttle

lemma Complete.shuttle (h : q.Complete) (s t) :
    Shuttle 0 (h.through s t) where
  tag := by simp
  etc J := by simp
  carry eq hc hc' B d := by
    simp at eq
    subst eq
    rw [h.through_eq]

lemma Same.shuttle (h : Same q s r t) : Shuttle 0 h.equiv := by
  have hh J : r.shape.etc J = q.shape.etc J := congrArg (·.eta J) h.arr.symm
  refine ⟨by rw [turned_zero,h.tag], fun J => by rw [fold_zero,hh],?_⟩
  intro J D D' eq
  simp at eq
  subst eq
  rw [hh]
  exact h.equiv_pose

lemma Rotate.shuttle {i} (h : Rotate i q s r t) : Shuttle (notch i) h.equiv := by
  have hh J : r.shape.etc J = fold (q.shape.etc J) l.perm (notch i) := by
    funext j
    rw [fold,notch]
    change (r.shape.step j).eta _ = Tori.shift _ ((q.shape.step j).eta _)
    split
    · rename_i e; rw [e,h.shape.step_i,Step.eta_map,zpow_one]
    · rename_i e;rw [h.shape.step_leg j e,zpow_zero,shift_one]
  refine ⟨?_,hh,?_⟩
  · funext j
    cases j with
    | inl j =>
      rw [turned,notch]
      split
      · rename_i e;rw [e,h.tag_i]
      · rename_i e;rw [h.tag_leg j e,Tag.F_zero]
    | inr j => exact h.tag_aux _
  · intro J D D' eq
    subst D'
    rw [hh]
    exact h.equiv_pose
