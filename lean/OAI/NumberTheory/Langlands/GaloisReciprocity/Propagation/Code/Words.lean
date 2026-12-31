module

public import OAI.NumberTheory.Langlands.PagesBasic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle

/-! Three-digit pages, star and spike reshape. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

open Real

namespace Code

variable {Y : Type} [AddCommGroup Y] {K : ℕ}

def rep (v : UnitAddCircle) : ℝ :=
  AddCircle.equivIco 1 (-1/2) v

theorem rep_coe (v) : (rep v : UnitAddCircle) = v := AddCircle.coe_equivIco

theorem rep_abs (v) : |rep v| = ‖v‖ := by
  have h : rep v ∈ Set.Ico (-1/2) (-1/2+1) :=
    (AddCircle.equivIco (1:ℝ) (-1/2) v).2
  have : ‖(rep v : UnitAddCircle)‖ = |rep v| := by
    rw [AddCircle.norm_coe_eq_abs_iff 1 (by norm_num), abs_le]
    constructor <;> norm_num <;> linarith [h.1,h.2]
  rwa [rep_coe, eq_comm] at this

def tap (K : ℕ) (v : UnitAddCircle) : ZMod K :=
  (⌊K * rep v⌋ : ℤ)

abbrev Word (Y : Type) (K : ℕ) := Y × ZMod K × ZMod K

def raw : Page (Word Y K) (Unit ⊕ Unit ⊕ Unit) :=
  (Page.one Y).prod ((Page.one _).prod (Page.one _))


abbrev Digit := Unit ⊕ Unit ⊕ Unit
abbrev dz : Digit := .inr (.inl ())
abbrev du : Digit := .inr (.inr ())

variable (K) (b : Y) (χ : Y →+ UnitAddCircle)

def base : Equiv.Perm (Word Y K) where
  toFun x := (x.1 - x.2.1.val • b, x.2)
  invFun x := (x.1 + x.2.1.val • b, x.2)
  left_inv _ := by simp
  right_inv _ := by simp

def flip : Equiv.Perm (Word Y K) where
  toFun x := (x.1, x.2.1, tap K (χ x.1) - x.2.2)
  invFun x := (x.1, x.2.1, tap K (χ x.1) - x.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem flip_flip (x) : flip K χ (flip K χ x) = x :=
  (flip K χ).left_inv x

/-- Spike page: apply flip, then base, then replace middle digit
by z' = z − floor(w / slope), using corrected last digit w. -/
def correct (c : ℝ) : Equiv.Perm (Word Y K) :=
  let tweak : Y → ZMod K → ZMod K :=
    fun y u => (⌊(u - tap K (χ y)).val / c⌋ : ℤ)
  ⟨fun x => (x.1, x.2.1 - tweak x.1 x.2.2, x.2.2),
   fun x => (x.1, x.2.1 + tweak x.1 x.2.2, x.2.2),
   fun _ => by simp, fun _ => by simp⟩


def reshape (c : ℝ) : Equiv.Perm (Word Y K) :=
  ((flip K χ).trans (base K b)).trans (correct K χ c)

def lowPage : Page (Word Y K) Digit :=
  raw.comap (base K b)

def spikePage (c : ℝ) : Page (Word Y K) Digit :=
  raw.comap (reshape K b χ c)

def low : Reading (Word Y K) :=
  (lowPage K b).read ({dz}ᶜ)

def aux (Y : Type) (K : ℕ) : Reading (Word Y K) :=
  raw.read {du}

def new (c : ℝ) : Reading (Word Y K) :=
  (spikePage K b χ c).read {dz}

variable {K} (c : ℝ)

def y0 (x : Word Y K) := x.1 - x.2.1.val • b

def w (x : Word Y K) := (flip K χ x).2.2 - tap K (χ (y0 b x))

def z' (x : Word Y K) := (reshape K b χ c x).2.1

omit [AddCommGroup Y] in
theorem same_aux (x y : Word Y K) :
    (aux Y K).part.same x y ↔ x.2.2 = y.2.2 := by
  simp [aux, raw, Page.same_part, du]
  rfl

omit [AddCommGroup Y] in
private theorem same_outer (x y : Word Y K) :
    (raw.part ({dz}ᶜ)).same x y ↔ x.1 = y.1 ∧ x.2.2 = y.2.2 := by
  simp [raw, Page.same_part, dz]
  exact ⟨fun h => ⟨h.1 (), h.2 ()⟩, fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩


theorem same_low (x y : Word Y K) :
    (low K b).part.same x y ↔ y0 b x = y0 b y ∧ x.2.2 = y.2.2 :=
  same_outer (base K b x) (base K b y)

theorem same_flip (x y : Word Y K) :
    ((low K b).comap (flip K χ)).part.same x y ↔
      y0 b x = y0 b y ∧ w b χ x = w b χ y := by
  refine (same_low b (flip K χ x) (flip K χ y)).trans
    (and_congr_right_iff.mpr ?_)
  intro (h : y0 b x = y0 b y)
  simp [w, h]

theorem same_new (x y : Word Y K) :
    (new K b χ c).part.same x y ↔ z' b χ c x = z' b χ c y := by
  simp [new, spikePage, Page.same_part, dz, raw, z']
  rfl

theorem lowPage_aux : (lowPage K b).read {du} = aux Y K := by
  refine Reading.ext (Partn.ext (fun x y => ?_))
  rw [same_aux]
  exact same_aux (base K b x) (base K b y)

theorem spike_outer :
    (spikePage K b χ c).read ({dz}ᶜ) = (low K b).comap (flip K χ) := by
  refine Reading.ext (Partn.ext (fun x y => ?_))
  exact (same_outer (reshape K b χ c x) (reshape K b χ c y)).trans
    (same_low b (flip K χ x) (flip K χ y)).symm

