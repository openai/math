module

public import OAI.NumberTheory.Langlands.LabelFinite

/-!
# Ports

Lens for a passive finite label as one factor of a larger label.
A port packages an embedding by adding a fresh label and relabelling
by a gate, forgetting the names on the fresh label. Ports support
strictly associative composition and easy extensionality, to streamline
label rearrangements throughout P8.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

abbrev Alphabet := Lab finiteKit

/-- An identification `B ≃ A × (-)`, keeping just the operations to read
and to overwrite the `A` coordinate. Both needed: the same read function
can be obtained after a controlled gate on the fresh coordinate. -/
structure Port (A B : Alphabet) where
  get : B → A
  put : B → A → B
  get_put (b : B) (a : A) : get (put b a) = a
  put_get (b : B) : put b (get b) = b
  put_put (b : B) (a a' : A) : put (put b a) a' = put b a'

namespace Port

variable {A B C D E : Alphabet}

attribute [simp] get_put put_get put_put

@[ext] theorem ext {f g : Port A B} (hp : ∀ b a, f.put b a = g.put b a) :
    f = g := by
  have hg : f.get = g.get := funext fun b => by
    rw [← f.get_put b (g.get b), hp, g.put_get]
  have := funext fun b => funext (hp b)
  cases f; cases g
  congr

/-- Port of a gate. -/
def _root_.OAI.NumberTheory.Langlands.Lab.Gate.port (g : A.Gate B) : Port A B where
  get := g.symm
  put _ := g
  get_put _ := g.symm_apply_apply
  put_get := g.apply_symm_apply
  put_put _ _ _ := rfl

@[simp] theorem get_port (g : A.Gate B) (b : B) : g.port.get b = g.symm b := rfl

@[simp] theorem put_port (g : A.Gate B) (b : B) (a : A) :
    g.port.put b a = g a := rfl

def refl (A : Alphabet) : Port A A := (Lab.Gate.refl A).port

@[simp] theorem get_refl (a : A) : (refl A).get a = a := rfl
@[simp] theorem put_refl (a a' : A) : (refl A).put a a' = a' := rfl

/-- Serial composition of ports (diagrammatic order). -/
def trans (f : Port A B) (g : Port B C) : Port A C where
  get c := f.get (g.get c)
  put c a := g.put c (f.put (g.get c) a)
  get_put _ _ := by rw [get_put, get_put]
  put_get _ := by rw [put_get, put_get]
  put_put _ _ _ := by rw [get_put, put_put, put_put]

@[simp] theorem get_trans (f : Port A B) (g : Port B C) (c : C) :
    (f.trans g).get c = f.get (g.get c) := rfl

@[simp] theorem put_trans (f : Port A B) (g : Port B C) (c : C) (a : A) :
    (f.trans g).put c a = g.put c (f.put (g.get c) a) := rfl

@[simp] theorem refl_trans (f : Port A B) : (refl A).trans f = f := rfl
@[simp] theorem trans_refl (f : Port A B) : f.trans (refl B) = f := rfl

theorem trans_assoc (f : Port A B) (g : Port B C) (h : Port C D) :
    (f.trans g).trans h = f.trans (g.trans h) := rfl

@[simp] theorem port_refl (A : Alphabet) : (Lab.Gate.refl A).port = refl A := rfl

theorem port_trans (f : A.Gate B) (g : B.Gate C) :
    (f.trans g).port = f.port.trans g.port := rfl

@[simp] theorem port_trans_symm (f : A.Gate B) : f.port.trans f.symm.port = refl A := by
  ext
  simp only [put_trans, put_port, Lab.Gate.symm_apply_apply, put_refl]

@[simp] theorem port_symm_trans (f : A.Gate B) : f.symm.port.trans f.port = refl B :=
  port_trans_symm f.symm

def left (A B : Alphabet) : Port A (A.prod B) where
  get := Prod.fst
  put x a := (a, x.2)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

def right (A B : Alphabet) : Port B (A.prod B) where
  get := Prod.snd
  put x b := (x.1, b)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

@[simp] theorem get_left (x : A.prod B) : (left A B).get x = x.1 := rfl
@[simp] theorem get_right (x : A.prod B) : (right A B).get x = x.2 := rfl

@[simp] theorem put_left (x : A.prod B) (a : A) : (left A B).put x a = (a, x.2) := rfl
@[simp] theorem put_right (x : A.prod B) (b : B) : (right A B).put x b = (x.1, b) := rfl

def prod (f : Port A C) (g : Port B D) : Port (A.prod B) (C.prod D) where
  get x := (f.get x.1, g.get x.2)
  put x y := (f.put x.1 y.1, g.put x.2 y.2)
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := by simp

@[simp] theorem get_prod (f : Port A C) (g : Port B D) (x : C.prod D) :
    (f.prod g).get x = (f.get x.1, g.get x.2) := rfl

@[simp] theorem put_prod (f : Port A C) (g : Port B D) (x : C.prod D) (y : A.prod B) :
    (f.prod g).put x y = (f.put x.1 y.1, g.put x.2 y.2) := rfl

@[simp] theorem left_prod (f : Port A C) (g : Port B D) :
    (left A B).trans (f.prod g) = f.trans (left C D) := by
  apply ext
  intro x a
  simp

@[simp] theorem right_prod (f : Port A C) (g : Port B D) :
    (right A B).trans (f.prod g) = g.trans (right C D) := by
  apply ext
  intro x a
  simp

/-- Independence of two ports into a larger label. -/
def Apart (f : Port A C) (g : Port B C) : Prop :=
  ∀ c a b, f.put (g.put c b) a = g.put (f.put c a) b

theorem apart (A B : Alphabet) : Apart (left A B) (right A B) :=
  fun _ _ _ => rfl

namespace Apart
variable {f : Port A C} {g : Port B C}

theorem symm (h : Apart f g) : Apart g f := fun _ _ _ => (h ..).symm

theorem get (h : Apart f g) (c : C) (b : B) : f.get (g.put c b) = f.get c :=
  calc f.get (g.put c b)
    _ = f.get (g.put (f.put c (f.get c)) b) := by rw [put_get]
    _ = f.get c := by rw [← h, get_put]

theorem pre_left (h : Apart f g) (u : Port D A) : Apart (u.trans f) g := by
  intro c d b
  rw [put_trans, put_trans, h, h.get]

theorem pre_right (h : Apart f g) (u : Port D B) : Apart f (u.trans g) :=
  (h.symm.pre_left u).symm

theorem post (h : Apart f g) (v : Port C D) : Apart (f.trans v) (g.trans v) := by
  intro d a b
  simp only [put_trans, get_put, put_put]
  rw [h]

/-- Pair independent ports. -/
def pair (h : Apart f g) : Port (A.prod B) C where
  get c := (f.get c, g.get c)
  put c x := f.put (g.put c x.2) x.1
  get_put _ _ := by rw [get_put, h.symm.get, get_put]; rfl
  put_get _ := by simp only [put_get]
  put_put _ _ _ := by rw [← h, put_put, put_put]

@[simp] theorem get_pair (h : Apart f g) (c : C) :
    h.pair.get c = (f.get c, g.get c) := rfl

@[simp] theorem put_pair (h : Apart f g) (c : C) (x : A.prod B) :
    h.pair.put c x = f.put (g.put c x.2) x.1 := rfl

@[simp] theorem left_pair (h : Apart f g) : (left A B).trans h.pair = f := by
  ext
  simp

@[simp] theorem right_pair (h : Apart f g) : (right A B).trans h.pair = g := by
  ext c b
  simp only [put_trans, get_pair, put_right, put_pair]
  rw [h, put_get]

end Apart

/-- Every port is a fresh extension followed by a gate. -/
theorem exists_gate (f : Port A B) :
    ∃ (C : Alphabet) (g : (A.prod C).Gate B), (left A C).trans g.port = f := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  have : Nonempty {b // f.get b = a₀} := ⟨⟨f.put b₀ a₀, f.get_put ..⟩⟩
  let C := Lab.ofFinite {b // f.get b = a₀}
  let e : (A.prod C).carrier ≃ B :=
    { toFun := fun x => f.put x.2.val x.1
      invFun := fun b => (f.get b, ⟨f.put b a₀, f.get_put ..⟩)
      left_inv := by
        rintro ⟨a, b, hb⟩
        change f.get b = a₀ at hb
        apply Prod.ext
        · exact f.get_put ..
        · apply Subtype.ext
          change f.put (f.put b a) a₀ = b
          rw [put_put, ← hb, put_get]
      right_inv := by
        intro b
        change f.put (f.put b a₀) (f.get b) = b
        rw [put_put, put_get] }
  refine ⟨C, ⟨e, trivial⟩, ?_⟩
  ext b a
  exact f.put_put b a₀ a

end Port

end OAI.NumberTheory.Langlands.GaloisReciprocity
