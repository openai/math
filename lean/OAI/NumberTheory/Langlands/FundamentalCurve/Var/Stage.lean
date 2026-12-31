module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Alg
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.ShapeBatch
public import OAI.NumberTheory.Langlands.TensorCoherence
public import OAI.NumberTheory.Langlands.AbelLength

/-!
# The A stage

Basic algebraic objects for variation (P2).

* `Stage`: one neutral slot in category C per noise value, equipped with a
  prescribed joint subspace for pairing slots. Words `Ctx Noise` hold
  independent copies (noise values fixed!). Also an arbitrary passive
  amplifier from category N. Each room has its own domain of regular cuts
  with a Hermitian degree.
* `Matching w`: perfect matching of the slots of w, built up pair-by-pair.
* `Roster w E ι`: register `ι` of sectors in passive amplifier `E`;
  for each sector a matching and a passive factor. Defines a carrier in
  the room (`w`, `E`). Euler inequalities hold on such carriers if the
  roster is `Split`; `Matching.mean` gives exact slopes, even horizontally.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

/-- Parameter `x` in the pivot matrix `[[x,1/2],[1/2,y]]`. -/
abbrev Noise := ↥(Set.Icc (7/8 : ℝ) (9/8))

structure Stage (M : ModeAlg) (N C : Ac.{0}) [Tensor N] [Abel C] [Tensor C] where
  amp : TFun N C
  slot : Noise → C
  pair : ∀ x y, Sb (slot x ⊗ₒ slot y)
  Regular : ∀ (w : Ctx Noise) (E : N), Sb (w.eval slot ⊗ₒ amp E) → Prop
  /-- Degree matrix; used on regular cuts. -/
  g : ∀ (w : Ctx Noise) (E : N), Sb (w.eval slot ⊗ₒ amp E) → M.Sq w.pos

variable {M : ModeAlg} {N C : Ac.{0}}
variable {w w' : Ctx Noise} {E F : N}

namespace Stage

variable [Tensor N] [Abel C] [Tensor C] (S : Stage M N C)

abbrev room (w : Ctx Noise) (E : N) : C :=
  w.eval S.slot ⊗ₒ S.amp E

def move (w : Ctx Noise) (f : Mor E F) : Mor (S.room w E) (S.room w F) :=
  w.eval S.slot ◁ₐ S.amp.map f

def join (w w' : Ctx Noise) (E F : N) :
    IsoA (S.room w E ⊗ₒ S.room w' F) (S.room (w.pair w') (E ⊗ₒ F)) :=
  (tInterchange ..).trans ((IsoA.refl _).tensor (S.amp.mul E F))

def reindex (e : w.Iso w') (E : N) : IsoA (S.room w E) (S.room w' E) :=
  (e.coh S.slot).tensor (.refl _)

end Stage

inductive Matching : Ctx Noise → Type
  | unit : Matching .one
  | pair (x y : Noise) : Matching (.pair (.leaf x) (.leaf y))
  | join {w w' : Ctx Noise} (l : Matching w) (r : Matching w') : Matching (w.pair w')
  | reindex {w w' : Ctx Noise} (m : Matching w) (e : w.Iso w') : Matching w'

namespace Matching

def eval [Abel C] [Tensor C] (slot : Noise → C)
    (success : ∀ x y, Sb (slot x ⊗ₒ slot y)) (m : Matching w) : Sb (w.eval slot) :=
  Matching.rec
    (motive := fun w _ => Sb (w.eval slot))
    ⊤ success
    (fun _ _ l r => l.tensor r)
    (fun _ e l => (e.coh slot).hom.push l)
    m

def det (x y : Noise) : ℝ := x.val * y.val - 1/4

variable (M) in
def pairMean (x y : Noise) : M.Sq (Unit ⊕ Unit) :=
  (-M.a / det x y) •
    Matrix.fromBlocks (y.val • 1) ((-1/2 : ℝ) • 1) ((-1/2 : ℝ) • 1) (x.val • 1)

variable (M) in
def mean (m : Matching w) : M.Sq w.pos :=
  Matching.rec
    (motive := fun w _ => M.Sq w.pos)
    0 (pairMean M)
    (fun _ _ l r => Matrix.fromBlocks l 0 0 r)
    (fun _ e l => l.submatrix e.equiv.symm e.equiv.symm)
    m

end Matching

structure Roster (w : Ctx Noise) (E : N) (ι : Type) where
  mat : ι → Matching w
  p : ι → N
  enter : ∀ i, Mor (p i) E

variable {ι : Type}

namespace Roster

def Split (r : Roster w E ι) : Prop :=
  ∃ π : (i : ι) → Mor E (r.p i), (∀ i, r.enter i ≫ₐ π i = aid _) ∧
    ∀ {i j}, i ≠ j → r.enter i ≫ₐ π j = 0

def tensor [Tensor N] {κ : Type} (r : Roster w E ι) (s : Roster w' F κ) :
    Roster (w.pair w') (E ⊗ₒ F) (ι × κ) where
  mat i := (r.mat i.1).join (s.mat i.2)
  p i := r.p i.1 ⊗ₒ s.p i.2
  enter i := r.enter i.1 ⊗ₐ s.enter i.2

def amp [Tensor N] (r : Roster w E ι) (F : N) : Roster w (E ⊗ₒ F) ι where
  mat := r.mat
  p i := r.p i ⊗ₒ F
  enter i := r.enter i ▷ₐ F

end Roster

namespace Stage

variable [Tensor N] [Abel C] [Tensor C] (S : Stage M N C)

def matched (m : Matching w) : Sb (w.eval S.slot) :=
  m.eval S.slot S.pair

def sector (r : Roster w E ι) (i : ι) : Sb (S.room w E) :=
  (S.matched (r.mat i)).tensor (S.amp.map (r.enter i)).range

def carrier [Fintype ι] (r : Roster w E ι) : Sb (S.room w E) :=
  Finset.univ.sup (S.sector r)

/-- Uncentered Euler coefficient (raw, not divided by total rank). -/
def euler [Measured C] [Fintype ι] (r : Roster w E ι) (X Y : M.Sq w.pos) : ℝ :=
  ∑ i, (len C).sb (S.sector r i) * M.cost ((r.mat i).mean M) X Y

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
