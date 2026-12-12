module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.GraphComparison

/-!
# Pushforward and pullback of limit states
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]

namespace LimitState

/-- Greatest target at most anchor u. -/
def forward (f : ∀ i, X i → Y i) (u : ℝ) (a : LimitState B X) : LimitState B Y :=
  graphQuotient f a (anchor B Y u)

/-- Least source at least anchor l. -/
def back (f : ∀ i, X i → Y i) (l : ℝ) (b : LimitState B Y) : LimitState B X :=
  graphKernel f (anchor B X l) b

theorem forward_def (f : ∀ i, X i → Y i) (u : ℝ) (a : LimitState B X) :
    forward f u a = graphQuotient f a (anchor B Y u) := by rfl

theorem back_def (f : ∀ i, X i → Y i) (l : ℝ) (b : LimitState B Y) :
    back f l b = graphKernel f (anchor B X l) b := by rfl

variable {a a' : LimitState B X} {b b' : LimitState B Y} {c : LimitState B Z}
variable {l u : ℝ} {f : ∀ i, X i → Y i}

theorem le_forward (hf : B.QuasiAdditive f) :
    b ≤ forward f u a ↔ Map f a b ∧ b ≤ anchor B Y u :=
  le_graphQuotient hf

theorem back_le (hf : B.QuasiAdditive f) :
    back f l b ≤ a ↔ anchor B X l ≤ a ∧ Map f a b :=
  graphKernel_le hf

theorem map_forward (hf : B.QuasiAdditive f) (u : ℝ) (a : LimitState B X) :
    Map f a (forward f u a) :=
  map_graphQuotient hf ..

theorem map_back (hf : B.QuasiAdditive f) (l : ℝ) (b : LimitState B Y) :
    Map f (back f l b) b :=
  map_graphKernel hf ..

theorem forward_le (hf : B.QuasiAdditive f) (u : ℝ) (a : LimitState B X) :
    forward f u a ≤ anchor B Y u :=
  graphQuotient_le hf ..

theorem le_back (hf : B.QuasiAdditive f) (l : ℝ) (b : LimitState B Y) :
    anchor B X l ≤ back f l b :=
  le_graphKernel hf ..

theorem Map.le_forward (h : Map f a b) (hb : b ≤ anchor B Y u) :
    b ≤ forward f u a :=
  (LimitState.le_forward h.quasi).mpr ⟨h, hb⟩

theorem Map.back_le (h : Map f a b) (ha : anchor B X l ≤ a) :
    back f l b ≤ a :=
  (LimitState.back_le h.quasi).mpr ⟨ha, h⟩

theorem map_from_forward (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i} :
    Map g (forward f u a) c ↔
      Map (fun i p => g i (f i p)) a c ∧ Map g (anchor B Y u) c :=
  map_from_graphQuotient hf

theorem map_to_back (hf : B.QuasiAdditive f) {g : ∀ i, Z i → X i} :
    Map g c (back f l b) ↔
      Map g c (anchor B X l) ∧ Map (fun i p => f i (g i p)) c b :=
  map_to_graphKernel hf

theorem Band.forward (ha : Band l u a) (hf : B.QuasiAdditive f) :
    Band l u (forward f u a) :=
  ha.graphQuotient (band_anchor B Y ha.ordered le_rfl) hf

theorem Band.back (hb : Band l u b) (hf : B.QuasiAdditive f) :
    Band l u (back f l b) :=
  (band_anchor B X le_rfl hb.ordered).graphKernel hb hf

theorem forward_mono (hf : B.QuasiAdditive f) (ha : a ≤ a') (u : ℝ) :
    forward f u a ≤ forward f u a' :=
  graphQuotient_mono hf ha le_rfl

theorem back_mono (hf : B.QuasiAdditive f) (hb : b ≤ b') (l : ℝ) :
    back f l b ≤ back f l b' :=
  graphKernel_mono hf le_rfl hb

theorem D_forward (hf : B.QuasiAdditive f) (u : ℝ) (a a' : LimitState B X) :
    D (forward f u a) (forward f u a') ≤ D a a' :=
  (D_graphQuotient hf ..).trans_eq (by rw [D_self, add_zero])

theorem D_back (hf : B.QuasiAdditive f) (l : ℝ) (b b' : LimitState B Y) :
    D (back f l b) (back f l b') ≤ D b b' :=
  (D_graphKernel hf ..).trans_eq (by rw [D_self, zero_add])

end LimitState

theorem StateFamily.Represents.forward {x : StateFamily B X} {a : LimitState B X} {f : ∀ i, X i → Y i}
    (hx : x.Represents a) (hf : B.QuasiAdditive f) (u : ℝ) :
    (forward f u x).Represents (LimitState.forward f u a) :=
  hx.graphQuotient (represents_anchor B Y u) hf
