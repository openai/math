module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Setup
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsFrob
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil

@[expose] public section
noncomputable section

/-!
# Local configuration quakes

Shapes and standard tags used to define stations in Paper 5.
Shape `g.shape l f r` uses the turned steps on the left; for adjacent exchange
we use it with `f.turn = r.turn`.
`slot` is the common shape used when colors are folded on high legs only and
all turns restore letters. In particular the shape is then subtype-free from
the individual folds (varying with lags).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil

/-- `none` means the residual tag; `some k` is the kth Frobenius
translate. -/
def hue (p : Nat.Primes) : Option ℤ → StringTag p
  | none => pTag p
  | some k => Tag.F k (beta p)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
open LatticeModifications FieldSetup

variable {F : Type} [Field F] [NumberField F] (g : Config F)
  {p : Nat.Primes} (l : g.setup.Scope p) (f r : Fold g.d.Leg)

/-- Slot shape. -/
def shape : g.setup.QuakeShape where
  step := (g.d.arrangement panel l.perm f).step
  order s := (cond s r f).order
  rank_one _ := rfl
  nodup _ := Fold.nodup _
  mem _ := Fold.mem _

def slot := g.shape l (g.d.highFold 0) (g.d.highFold 0)

/-- Extend any leg tags to panels (no auxiliary panels in P5).
Useful as a map even across arbitrary tag deformations. -/
def legTags (t : g.d.Leg → StringTag p) : g.setup.clock.Panel → StringTag p :=
  Sum.elim t Fin.elim0

variable (p) in
/-- Extend `Coil.hue` tags to panels. -/
def tones (k : g.d.Leg → Option ℤ) := g.legTags (Coil.hue p ∘ k)

variable (p) in
/-- Turned standard tags. -/
def tags (k : g.d.Leg → ℤ) := g.tones p (some ∘ k)

variable (p) in
/-- Standard low, residual high. -/
def lids := g.tones p (Sum.elim (fun _ => some 0) (fun _ => none))

@[simp] lemma shape_left : (g.shape l f r).order false = f.order := rfl
@[simp] lemma shape_right : (g.shape l f r).order true = r.order := rfl
lemma shape_step : (g.shape l f r).step = (g.d.arrangement panel l.perm f).step := rfl

@[simp] lemma slot_order (s) : (g.slot l).order s = g.d.order := by cases s <;> rfl

@[simp] lemma slot_ordinary : (g.slot l).Ordinary := rfl

lemma legTags_inl (t) (i) : g.legTags (p:=p) t (.inl i) = t i := rfl
lemma tones_inl (k i) : g.tones p k (.inl i) = Coil.hue p (k i) := rfl
lemma tags_inl (k i) : g.tags p k (.inl i) = Tag.F (k i) (Coil.beta p) := rfl
lemma lids_low (i) : g.lids p (.inl (.inl i)) = Coil.beta p := Tag.F_zero _
lemma lids_high (i) : g.lids p (.inl (.inr i)) = Coil.pTag p := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
