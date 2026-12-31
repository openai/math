module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Recipe
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.PortPi
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate

/-!
# Palette of a recipe in a given climate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Recipe

open GaloisReciprocity Lab

variable {G I : Type} [Finite I] (R : Recipe G I)

/-- Two keep readings at once. -/
abbrev Lock := R.Hot.prod R.Hot

set_option backward.isDefEq.respectTransparency.types false in
/-- Expose the two keep readings, with word for complement. -/
def openBox (g : G) : Gate R.stock.core (R.Lock.prod R.V) where
  toEquiv := {
    toFun := fun a => ((a.2.1 + R.M g a.1, a.2.1 + R.b a.2.2), a.2.2)
    invFun := fun t =>
      let z := t.1.2 - R.b t.2
      ((R.M g).symm (t.1.1 - z), z, t.2)
    left_inv := by intro; simp
    right_inv := by intro; simp
  }
  isMap' := True.intro


def lock (g : G) : Port R.Lock R.stock.core :=
  (Port.left _ _).trans (R.openBox g).symm.port

def word (g : G) : Port R.V R.stock.core :=
  (Port.right _ _).trans (R.openBox g).symm.port

/-- First keep. -/
def rod (g : G) : Port R.Hot R.stock.core :=
  (Port.left _ _).trans (R.lock g)

@[simp] theorem get_rod (g : G) (a : R.stock.core) :
    (R.rod g).get a = a.2.1 + R.M g a.1 := rfl

@[simp] theorem get_word (g : G) (a : R.stock.core) :
    (R.word g).get a = a.2.2 := rfl

def pinDry : Port R.Hot R.stock.Rest where
  get a := a.1 + R.b a.2
  put a x := (x - R.b a.2, a.2)
  get_put _ _ := sub_add_cancel ..
  put_get _ := by simp
  put_put _ _ _ := rfl

/-- Second keep. (Same reading as second part of lock port.) -/
def pin : Port R.Hot R.stock.core := R.pinDry.trans (.right _ _)

@[simp] theorem get_pin (a : R.stock.core) :
    R.pin.get a = a.2.1 + R.b a.2.2 := rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Latch adds two signals into coordinates on a copy. -/
def latch : Gate (R.stock.core.prod R.stock.core) (R.stock.core.prod R.stock.core) where
  toEquiv := {
    toFun t := (t.1, t.2.1 + t.1.1, t.2.2.1 + R.b t.1.2.2, t.2.2.2)
    invFun t := (t.1, t.2.1 - t.1.1, t.2.2.1 - R.b t.1.2.2, t.2.2.2)
    left_inv := by intro; simp
    right_inv := by intro; simp
  }
  isMap' := True.intro

theorem latch_apply (t : R.stock.core.prod R.stock.core) :
    R.latch t = (t.1, t.2.1 + t.1.1, t.2.2.1 + R.b t.1.2.2, t.2.2.2) := rfl

/-- Readout with noise added. -/
def sense (i : I) : Port (R.Phase i) (R.Cell i) where
  get a := a.1 + R.embedNoise i a.2
  put a x := (x - R.embedNoise i a.2, a.2)
  get_put _ _ := sub_add_cancel ..
  put_get _ := by simp
  put_put _ _ _ := rfl

omit [Finite I] in
@[simp] theorem get_sense (i : I) (a : R.Cell i) :
    (R.sense i).get a = a.1 + R.embedNoise i a.2 := rfl

section

variable (i : I)

/-- Add to phase. -/
def addPhase (v : R.Phase i) (a : R.stock.Fresh) : R.stock.Fresh :=
  (Port.coord R.Cell i).put a ((a i).1 + v, (a i).2)

@[simp] theorem addPhase_self (v : R.Phase i) (a : R.stock.Fresh) :
    R.addPhase i v a i = ((a i).1 + v, (a i).2) :=
  Port.put_coord_self ..

@[simp] theorem addPhase_other (v : R.Phase i) (a : R.stock.Fresh) (j : I) (hj : j ≠ i) :
    R.addPhase i v a j = a j := Port.put_coord_of_ne _ hj _ _

theorem addPhase_addPhase (v w : R.Phase i) (a : R.stock.Fresh) :
    R.addPhase i v (R.addPhase i w a) = R.addPhase i (w + v) a := by
  funext j; by_cases hj : j = i
  · subst j; simp [add_assoc]
  · simp [hj]


@[simp] theorem addPhase_zero (a : R.stock.Fresh) :
    R.addPhase i 0 a = a := by
  funext j; by_cases hj : j = i
  · subst j; simp
  · simp [hj]

variable (A : Alphabet)

/-- Add phase in a cell, controlled by an outside letter. -/
def shift (f : A → R.Phase i) : Gate (A.prod R.stock.Fresh) (A.prod R.stock.Fresh) where
  toEquiv := {
    toFun t := (t.1, R.addPhase i (f t.1) t.2)
    invFun t := (t.1, R.addPhase i (-(f t.1)) t.2)
    left_inv := by intro; simp [addPhase_addPhase]
    right_inv := by intro; simp [addPhase_addPhase]
  }
  isMap' := True.intro

/-- The port of a whole cell with shift. -/
def sock (f : A → R.Phase i) : Port (R.Cell i) (A.prod R.stock.Fresh) :=
  ((Port.coord R.Cell i).trans (.right _ _)).trans (R.shift i A f).symm.port

@[simp] theorem get_sock (f : A → R.Phase i) (t : A.prod R.stock.Fresh) :
    (R.sock i A f).get t = ((t.2 i).1 + f t.1, (t.2 i).2) :=
  R.addPhase_self ..

end

/-- High sensor. Shift from label. -/
def listen (i : I) (h : G) : Port (R.Cell i) R.stock.full :=
  R.sock i R.stock.core (fun a => R.mix i (R.M h a.1))

@[simp] theorem get_listen (i : I) (h : G) (t : R.stock.full) :
    (R.listen i h).get t = ((t.2 i).1 + R.mix i (R.M h t.1.1), (t.2 i).2) :=
  R.get_sock ..


/-- Dry sensor. Shift from stored message. -/
def play (i : I) : Port (R.Cell i) R.stock.dry :=
  R.sock i R.stock.Rest (fun a => R.msg i a.2)

/-- Nuisance phase removed to get word-dependent contribution. -/
def nuisance (i : I) (g h : G) (a : R.stock.core) : R.Phase i :=
  R.mix i (R.M h (a.1 - (R.M g).symm (R.b a.2.2)))

/-- Adjust phase to match the high sensor. -/
def hook (i : I) (g h : G) : Gate R.stock.full R.stock.full :=
  (R.shift i R.stock.core (R.nuisance i g h)).symm

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Recipe

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

variable {S : Static}

/-- A noisy sensor: heat on a readout, then cool on the noise channel;
cool this channel again and heat it back. -/
def resonant {A B D : Alphabet} (C : Climate S) (read : Port B A) (noise : Port D A)
    (t : ℝ) : S.Flag A :=
  ((C.tag read t + C.tag noise (-t)) + C.tag noise (-t)) + C.tag noise t

namespace Recipe

variable {G I : Type} [Finite I] (R : Recipe G I)

/-- Noisy reading for a high sensor. -/
def read (i : I) (h : G) : Port (R.Phase i) R.stock.full :=
  (R.sense i).trans (R.listen i h)

/-- Unshifted cell port. -/
def hole (i : I) : Port (R.Cell i) R.stock.full :=
  (Port.coord R.Cell i).trans (.right _ _)

/-- Noise port. -/
def noise (i : I) : Port (R.Noise i) R.stock.full :=
  (Port.right _ _).trans (R.hole i)

@[simp] theorem get_read (i : I) (h : G) (a : R.stock.full) :
    (R.read i h).get a =
      ((a.2 i).1 + R.mix i (R.M h a.1.1)) + R.embedNoise i (a.2 i).2 := by
  simp [read]

/-- Hot port on full palette. -/
def hot : Port R.Hot R.stock.full :=
  (Port.left _ _).trans (.left _ _)

variable (C : Climate S)

/-- Recipe palette. -/
abbrev palette : Palette S G I where
  toStock := R.stock
  x g := C.tag (R.word g) (-R.theta)
  k g := C.tag (R.rod g) R.theta
  k' := C.tag R.pin R.theta
  cold := C.thermal _ (-R.theta)
  heat := C.thermal _ R.theta
  latch := R.latch
  y i h := resonant C (R.read i h) (R.noise i) R.theta
  z i := S.run (R.play i) (resonant C (R.sense i) (.right _ _) R.theta)
  hook := R.hook

/-- Budget conditions feeding into twist estimates. -/
structure Frame (B : ℝ) : Prop where
  theta_pos : 0 < R.theta
  theta_le : R.theta ≤ 1
  hot : 1 ≤ R.theta^2 * Real.log (Nat.card R.Hot)
  core : R.theta^2 * Real.log (Nat.card R.stock.core) ≤ B^2
  y_hot (i h) : -(10 / Nat.card I) ≤
    ((R.palette C).y i h).pair (C.tag R.hot (-R.theta))

end Recipe
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
