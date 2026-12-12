module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.GraphComparison

/-!
# Pushing objects forward and backward

Universal properties at arbitrary temperatures.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

variable [Digit]

open Filter OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : Batch ι} {X Y Z : ι → Type}
variable [Arena.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]

namespace Obj

/-- Greatest target at most anchor u. -/
def forward (f : ∀ i, X i → Y i) (u : ℝ) (a : Obj B X) : Obj B Y :=
  boxQ f a (anchor B Y u)

/-- Least source at least anchor l. -/
def back (f : ∀ i, X i → Y i) (l : ℝ) (b : Obj B Y) : Obj B X :=
  boxK f (anchor B X l) b

theorem forward_def (f : ∀ i, X i → Y i) (u : ℝ) (a : Obj B X) :
    forward f u a = boxQ f a (anchor B Y u) := by rfl

theorem back_def (f : ∀ i, X i → Y i) (l : ℝ) (b : Obj B Y) :
    back f l b = boxK f (anchor B X l) b := by rfl

variable {a a' : Obj B X} {b b' : Obj B Y} {c : Obj B Z}
variable {l u : ℝ} {f : ∀ i, X i → Y i}

theorem le_forward (hf : B.QuasiAdditive f) :
    b ≤ forward f u a ↔ Map f a b ∧ b ≤ anchor B Y u :=
  le_boxQ hf

theorem back_le (hf : B.QuasiAdditive f) :
    back f l b ≤ a ↔ anchor B X l ≤ a ∧ Map f a b :=
  boxK_le hf

theorem map_forward (hf : B.QuasiAdditive f) (u : ℝ) (a : Obj B X) :
    Map f a (forward f u a) :=
  map_boxQ hf ..

theorem map_back (hf : B.QuasiAdditive f) (l : ℝ) (b : Obj B Y) :
    Map f (back f l b) b :=
  map_boxK hf ..

theorem forward_le (hf : B.QuasiAdditive f) (u : ℝ) (a : Obj B X) :
    forward f u a ≤ anchor B Y u :=
  boxQ_le hf ..

theorem le_back (hf : B.QuasiAdditive f) (l : ℝ) (b : Obj B Y) :
    anchor B X l ≤ back f l b :=
  le_boxK hf ..

theorem Map.le_forward (h : Map f a b) (hb : b ≤ anchor B Y u) :
    b ≤ forward f u a :=
  (Obj.le_forward h.quasi).mpr ⟨h, hb⟩

theorem Map.back_le (h : Map f a b) (ha : anchor B X l ≤ a) :
    back f l b ≤ a :=
  (Obj.back_le h.quasi).mpr ⟨ha, h⟩

theorem map_from_forward (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i} :
    Map g (forward f u a) c ↔
      Map (fun i p => g i (f i p)) a c ∧ Map g (anchor B Y u) c :=
  map_from_boxQ hf

theorem map_to_back (hf : B.QuasiAdditive f) {g : ∀ i, Z i → X i} :
    Map g c (back f l b) ↔
      Map g c (anchor B X l) ∧ Map (fun i p => f i (g i p)) c b :=
  map_to_boxK hf

theorem Band.forward (ha : Band l u a) (hf : B.QuasiAdditive f) :
    Band l u (forward f u a) :=
  ha.boxQ (band_anchor B Y ha.ordered le_rfl) hf

theorem Band.back (hb : Band l u b) (hf : B.QuasiAdditive f) :
    Band l u (back f l b) :=
  (band_anchor B X le_rfl hb.ordered).boxK hb hf

theorem forward_mono (hf : B.QuasiAdditive f) (ha : a ≤ a') (u : ℝ) :
    forward f u a ≤ forward f u a' :=
  boxQ_mono hf ha le_rfl

theorem back_mono (hf : B.QuasiAdditive f) (hb : b ≤ b') (l : ℝ) :
    back f l b ≤ back f l b' :=
  boxK_mono hf le_rfl hb

theorem D_forward (hf : B.QuasiAdditive f) (u : ℝ) (a a' : Obj B X) :
    D (forward f u a) (forward f u a') ≤ D a a' :=
  (D_boxQ hf ..).trans_eq (by rw [D_self, add_zero])

theorem D_back (hf : B.QuasiAdditive f) (l : ℝ) (b b' : Obj B Y) :
    D (back f l b) (back f l b') ≤ D b b' :=
  (D_boxK hf ..).trans_eq (by rw [D_self, zero_add])

end Obj

theorem Raw.Shows.forward {x : Raw B X} {a : Obj B X} {f : ∀ i, X i → Y i}
    (hx : x.Shows a) (hf : B.QuasiAdditive f) (u : ℝ) :
    (forward f u x).Shows (Obj.forward f u a) :=
  hx.boxQ (shows_anchor B Y u) hf
