module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rattle
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ModelAPI

/-!
# Which dye? A mode for each block; one additional mode for the singleton

For each engaged tip:
* `left` means the x step, `right` means the y step. Taken in order,
  x then y, with orientation *old → new*.
* One extra mode `dab`: singleton (`y.down`) block on y's moving
  factor, possibly with opposite orientation *new → old*, such that
  the dye is the center itself. Thus on an up-step y this duplicates
  an ordinary mode, on a down-step y this uses the reverse comparison.

`acrylic` is a cleared comparison. Along y, from old to new,
K; from new to old, K'. Along x, from old to new, K' of the swapped
square.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Exchange

namespace TipData

variable {n : ℕ} {E : Type}

inductive Mode (a : TipData n E)
  | left (e : E) (hi : Bool)
  | right (e : E) (hi : Bool)
  | dab

namespace Mode

variable {a : TipData n E} {A B : Type} [CommRing A] [CommRing B]

def pick {α : Sort*} (m : a.Mode) (x y : α) : α :=
  match m with | .left .. => x | .right .. | .dab => y

def step (m : a.Mode) : Step n E := m.pick a.x a.y

def e : a.Mode → E
  | .left e _ | .right e _ => e
  | .dab => a.y.factor

def high : a.Mode → Bool
  | .left _ hi | .right _ hi => hi
  | .dab => a.y.down

def back : a.Mode → Bool
  | .dab => a.y.down
  | .left .. | .right .. => false

def dye (m : a.Mode) (t u v : A) : A :=
  match m with
  | .left e hi => Exchange.dye a.y.rev a.x.rev t u v e (!hi)
  | .right e hi => Exchange.dye a.x a.y t u v e hi
  | .dab => u

lemma dye_map (m : a.Mode) (f : A →+* B) (t u v : A) :
    m.dye (f t) (f u) (f v) = f (m.dye t u v) := by
  cases m
  · exact Exchange.dye_map ..
  · exact Exchange.dye_map ..
  · rfl

def acrylic (m : a.Mode) (d : Square n E A) (γ α : A) : MatFamily n E A :=
  m.pick (d.swap.K' a.y α) (if m.back then d.K' a.x γ else d.K a.x γ)

def bead (m : a.Mode) (d : Square n E A) (γ α : A) : A :=
  (m.step.block m.e m.high (m.acrylic d γ α)).det

variable (m : a.Mode)

lemma pick_map {σ τ : Sort*} (f : σ → τ) (x y : σ) :
    m.pick (f x) (f y) = f (m.pick x y) := by cases m <;> rfl

lemma acrylic_map (f : A →+* B) (d : Square n E A) (γ α : A) :
    m.acrylic (d.map f) (f γ) (f α) = MatFamily.map f (m.acrylic d γ α) := by
  unfold acrylic
  rw [← m.pick_map (MatFamily.map f)]
  split <;> simp only [Square.K',Square.K,Square.swap,Square.map,map_mul,Step.map_shrink,
    ← map_inv,Gauge.matrix_map]

lemma bead_map (f : A →+* B) (d : Square n E A) (γ α : A) :
    m.bead (d.map f) (f γ) (f α) = f (m.bead d γ α) := by
  rw [bead,bead,acrylic_map,Step.block_map,RingHom.map_det]

variable {P : Profile n E} {t : P.Tip}

def leg (h : t.info = some a) : P.Leg := m.pick (t.fst h) (t.snd h)

lemma word_leg (h : t.info = some a) : P.word.get (m.leg h) = m.step := by
  rw [leg, ← m.pick_map P.word.get,t.word_fst,t.word_snd,step]

end Mode

namespace Mode

open Wall
variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {i : R.I} {a : TipData R.n R.E} (m : a.Mode)

def panel (h : (r.tip i).info = some a) : S.Panel :=
  ⟨i,.inl (m.leg h)⟩

lemma panel_eq (h : (r.tip i).info = some a) :
    m.panel h = m.pick (r.left h) (r.right h) := by cases m <;> rfl

end Mode
end TipData

end OAI.NumberTheory.Langlands.LatticeModifications
