module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Bank
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.Adjoin
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Tag
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.ScoreCAT

/-! Operations on the active part of a label. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity
variable {A B C Y : Alphabet}

namespace Port

def engage (p : Port Y A) (g : Y.Gate Y) : A.Gate A :=
  ⟨{ toFun := fun a => p.put a (g (p.get a))
     invFun := fun a => p.put a (g.symm (p.get a))
     left_inv := by intro a; simp
     right_inv := by intro a; simp }, trivial⟩

variable (p : Port Y A) (g : Y.Gate Y)

lemma engage_apply (a) : p.engage g a = p.put a (g (p.get a)) := rfl

lemma engage_symm (a) : (p.engage g).symm a = p.put a (g.symm (p.get a)) := rfl

lemma trans_engage : p.trans (p.engage g).port = g.port.trans p := by
  exact ext fun a y => by simp [engage_apply, engage_symm]

variable {p}

lemma Apart.trans_engage {q : Port C A} (h : p.Apart q) : q.trans (p.engage g).port = q := by
  refine ext fun a y => ?_
  simp [engage_apply, engage_symm, h.get, show ∀ x y z, p.put (q.put x y) z = _ from fun x y z => h x z y]

end Port

namespace Chamber
variable {S : Static}

/-- A static independent spectator. -/
def Backdrop (p : Port Y A) (v : S.Flag A) : Prop :=
  ∃ (C : Alphabet) (q : Port C A), p.Apart q ∧ ∃ u, v = S.run q u

namespace Backdrop
variable {p : Port Y A} {v : S.Flag A}

lemma zero (p : Port Y A) : Backdrop p (0 : S.Flag A) := by
  let q : Port (Lab.ofFinite Unit) A :=
    ⟨fun _ => (), fun a _ => a, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  exact ⟨_, q, fun _ _ _ => rfl, 0, (S.run_zero _).symm⟩

lemma adjoin (h : Backdrop p v) (w : S.Flag B) :
    Backdrop (p.trans (.left _ _)) (S.screen.adjoin v w) := by
  obtain ⟨C,q,a,u,rfl⟩ := h
  refine ⟨_, q.prod (.refl B), ?_, S.screen.adjoin u w, ?_⟩
  · intro x y z
    exact Prod.ext (a ..) rfl
  · simpa using! (S.screen.run_prod_adjoin u w q (.refl _)).symm

lemma idle (h : Backdrop p v) (B : Alphabet) :
    Backdrop (p.prod (.refl B)) (S.run (.left _ B) v) := by
  obtain ⟨C,q,a,u,rfl⟩ := h
  exact ⟨_, q.trans (.left _ _), fun _ _ _ => Prod.ext (a ..) rfl, u, (S.run_trans ..).symm⟩

lemma fixed (h : Backdrop p v) (g : Y.Gate Y) : S.run (p.engage g).port v = v := by
  obtain ⟨C,q,a,u,rfl⟩ := h
  rw [← Rack.run_trans, a.trans_engage]

lemma restore (h : Backdrop p v) (T : Thermal S) (t : ℝ) :
    v + T.tag p t + T.tag p (-t) = v := by
  obtain ⟨C,q,a,u,rfl⟩ := h
  have e (t) := S.screen.run_adjoin u (T.heat Y t) a.symm
  change ∀ t, S.screen.run _ _ = S.run q u + T.tag p t at e
  have d := S.screen.run_adjoin (0 : S.Flag C) (T.heat Y (-t)) a.symm
  rw [Rack.run_zero, zero_add] at d
  change _ = T.tag p (-t) at d
  rw [← e, ← d, ← Rack.run_add, ← Screen.adjoin_add, add_zero, T.add, add_neg_cancel, e,
    T.tag_zero, add_zero]

end Backdrop

lemma Thermal.engage_tag (T : Thermal S) (p : Port Y A) (g : Y.Gate Y) (t) :
    S.run (p.engage g).port (T.tag p t) = T.tag p t := by
  rw [T.run_tag, p.trans_engage, T.tag_pre]

section Row
variable [AddCommGroup B]
def shove (r : Y → B) : (Y.prod B).Gate (Y.prod B) :=
  ⟨{ toFun := fun (y,z) => (y, z - r y)
     invFun := fun (y,z) => (y, z + r y)
     left_inv := by rintro ⟨y,z⟩; simp
     right_inv := by rintro ⟨y,z⟩; simp }, trivial⟩

variable (p : Port Y A) (r : Y → B)

def pluck := (p.prod (.refl B)).engage (shove r)

lemma pluck_apply (x : A.prod B) : pluck p r x = (x.1, x.2 - r (p.get x.1)) := by
  change (p.put x.1 (p.get x.1), _) = _
  rw [p.put_get]
  rfl

lemma pluck_symm (x : A.prod B) : (pluck p r).symm x = (x.1, x.2 + r (p.get x.1)) := by
  change (p.put x.1 (p.get x.1), _) = _
  rw [p.put_get]
  rfl

lemma pluck_tag (T : Thermal S) (t) :
    S.run (pluck p r).port (T.tag (p.prod (.refl B)) t) = T.tag (p.prod (.refl B)) t :=
  T.engage_tag ..

end Row

section Col
variable [AddCommGroup Y]
def stroke (c : B → Y) : (Y.prod B).Gate (Y.prod B) :=
  ⟨{ toFun := fun (y,z) => (y - c z, z)
     invFun := fun (y,z) => (y + c z, z)
     left_inv := by rintro ⟨y,z⟩; simp
     right_inv := by rintro ⟨y,z⟩; simp }, trivial⟩

variable (p : Port Y A) (c : B → Y)

def tap := (p.prod (.refl B)).engage (stroke c)

lemma tap_apply (x : A.prod B) : tap p c x = (p.put x.1 (p.get x.1 - c x.2), x.2) := rfl
lemma tap_symm (x : A.prod B) : (tap p c).symm x = (p.put x.1 (p.get x.1 + c x.2), x.2) := rfl

lemma tap_back {p : Port Y A} {v : S.Flag A} (h : Backdrop p v) (w : S.Flag B)
    (hw : ∀ {D} (q q' : Port B D), q.get = q'.get → S.run q w = S.run q' w) :
    S.run (tap p c).port (S.screen.adjoin v w) = S.screen.adjoin v w := by
  change S.run _ (S.run _ v + S.run _ w) = _
  rw [Rack.run_add]
  have e := (h.idle B).fixed (stroke c)
  change S.run (tap p c).port _ = _ at e
  rw [e, ← Rack.run_trans]
  rw [hw ((Port.right A B).trans (tap p c).port) (.right _ _) rfl]
  rfl

end Col

end Chamber
end OAI.NumberTheory.Langlands.GaloisReciprocity
