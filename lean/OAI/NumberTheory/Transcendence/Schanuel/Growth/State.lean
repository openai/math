module

public import OAI.Analysis.UltrafilterScale
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Laws

/-!
# Order and length of limit states

A `ScaledFamily` specifies the finite state spaces and their normalization.
A `StateFamily` is admissible when it is bounded and the identity and negation
have zero normalized defect. A `LimitState` is an admissible family modulo
mutual domination. Its order tests whether the directed defect vanishes.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter
open scoped Alphabet unitInterval

@[expose] section

/-- A family of finite state spaces indexed by a weighted ultrafilter. -/
structure ScaledFamily (ι : Type*) extends Scale ι where
  arena : ι → StateSpace

variable {ι : Type*}

/-- A section of the family of state spaces. -/
abbrev StateFamily (B : ScaledFamily ι) (X : ι → Type) := ∀ i, B.arena i (X i)

namespace ScaledFamily

variable (B : ScaledFamily ι)

/-- Scaled logarithmic size of a family of label sets. -/
def mass (X : ι → Type) : RealGerm B.U := B.eval fun i => width (X i)

theorem mass_nonneg (X : ι → Type) : 0 ≤ B.mass X :=
  B.eval_nonneg (Eventually.of_forall fun _ => width_nonneg _)

@[simp] theorem mass_prod (X Y : ι → Type) [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] :
    B.mass (fun i => X i × Y i) = B.mass X + B.mass Y := by
  simp [mass, Scale.eval_add]

end ScaledFamily

namespace StateFamily

variable {B : ScaledFamily ι} {X Y : ι → Type}

theorem alphabet (x : StateFamily B X) : ∀ i, Alphabet (X i) :=
  fun i => (B.arena i).alphabet (x i)

def anchor (B : ScaledFamily ι) (X : ι → Type) [∀ i, Alphabet (X i)] (t : ℝ) :
    StateFamily B X :=
  fun i => (B.arena i).anchor (X i) t

def length (x : StateFamily B X) : RealGerm B.U :=
  B.eval fun i => (B.arena i).length (x i)

def sq (x y : StateFamily B X) : RealGerm B.U := B.eval fun i => dist (x i) (y i) ^ 2

def defect [∀ i, AddCommGroup (Y i)] (f : ∀ i, X i → Y i)
    (x : StateFamily B X) (y : StateFamily B Y) : RealGerm B.U :=
  B.eval fun i => StateSpace.defect (f i) (x i) (y i)

variable [∀ i, AddCommGroup (X i)]

def D (target source : StateFamily B X) := defect (fun _ => id) source target

/-- Actual temperature caps in each finite arena, ultrafilter-eventually. -/
def Caps (l u : ℝ) (x : StateFamily B X) : Prop :=
  ∀ᶠ i in B.U, StateSpace.Caps l u (x i)

def Bounded (x : StateFamily B X) : Prop := ∃ l u, Caps l u x

/-- Uniform bounds and vanishing self defects. -/
structure Admissible (x : StateFamily B X) : Prop where
  bounded : Bounded x
  self_id : defect (fun _ => id) x x = 0
  self_neg : defect (fun _ a => -a) x x = 0

/-- Mutual domination by vanishing directed defect. -/
structure Equivalent (x y : StateFamily B X) : Prop where
  le : D x y = 0
  ge : D y x = 0

end StateFamily

end

namespace StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Y : ι → Type}

theorem length_anchor [∀ i, Alphabet (X i)] (B : ScaledFamily ι) (t : ℝ) :
    length (anchor B X t) = algebraMap ℝ _ t * B.mass X := by
  simp only [length, anchor, StateSpace.length_anchor, Scale.eval_const_mul, ScaledFamily.mass]

variable [StateSpace.Facts]

section
variable [∀ i, AddCommGroup (Y i)]

theorem defect_nonneg (f : ∀ i, X i → Y i) (x : StateFamily B X) (y : StateFamily B Y) :
    0 ≤ defect f x y :=
  B.eval_nonneg (Eventually.of_forall fun _ => StateSpace.defect_nonneg ..)

theorem defect_eq_zero_of_caps (f : ∀ i, X i → Y i) {x : StateFamily B X} {y : StateFamily B Y}
    {t : ℝ} (hx : ∀ᶠ i in B.U, StateSpace.Lower t (x i)) (hy : ∀ᶠ i in B.U, StateSpace.Upper t (y i)) :
    defect f x y = 0 := by
  rw [defect, ← Scale.eval_zero]
  exact B.eval_congr ((hx.and hy).mono fun _ h => StateSpace.defect_eq_zero_of_caps _ h.1 h.2)

end

variable [∀ i, AddCommGroup (X i)]

variable {x y z : StateFamily B X} {l u : ℝ}

omit [StateSpace.Facts] in
theorem Caps.ordered (h : Caps l u x) : l ≤ u :=
  h.exists.choose_spec.ordered

omit [StateSpace.Facts] in
theorem Caps.lower (h : Caps l u x) : ∀ᶠ i in B.U, StateSpace.Lower l (x i) :=
  h.mono fun _ h => h.lower

omit [StateSpace.Facts] in
theorem Caps.upper (h : Caps l u x) : ∀ᶠ i in B.U, StateSpace.Upper u (x i) :=
  h.mono fun _ h => h.upper

theorem Caps.enlarge (h : Caps l u x) {l' u' : ℝ} (hl : l' ≤ l) (hu : u ≤ u') :
    Caps l' u' x :=
  h.mono fun _ h => h.mono hl hu

theorem Bounded.pair [∀ i, AddCommGroup (Y i)] {y : StateFamily B Y}
    (hx : Bounded x) (hy : Bounded y) : ∃ l u, Caps l u x ∧ Caps l u y := by
  obtain ⟨_, _, hx⟩ := hx
  obtain ⟨_, _, hy⟩ := hy
  exact ⟨_, _, hx.enlarge (min_le_left ..) (le_max_left ..),
    hy.enlarge (min_le_right ..) (le_max_right ..)⟩

section
variable (B X) [∀ i, Alphabet (X i)]

theorem caps_anchor {t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    Caps l u (anchor B X t) :=
  Eventually.of_forall fun _ => StateSpace.caps_anchor _ hl hu

theorem live_anchor (t : ℝ) : Admissible (anchor B X t) :=
  let h := caps_anchor B X (le_refl t) (le_refl t)
  ⟨⟨_, _, h⟩, defect_eq_zero_of_caps _ h.lower h.upper, defect_eq_zero_of_caps _ h.lower h.upper⟩

end

theorem D_nonneg (x y : StateFamily B X) : 0 ≤ D x y := defect_nonneg ..

theorem D_sub (x y : StateFamily B X) :
    D x y - D y x = length x - length y := by
  simp only [D, defect, length, ← Scale.eval_sub]
  exact B.eval_congr (Eventually.of_forall fun _ => StateSpace.D_sub ..)

theorem D_triangle (x y z : StateFamily B X) : D x z ≤ D x y + D y z := by
  rw [add_comm]
  simp only [D, defect, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun i =>
    StateSpace.defect_comp id (AddMonoidHom.id _) (z i) (y i) (x i))

theorem D_trans (h : D x y = 0) (k : D y z = 0) : D x z = 0 :=
  le_antisymm (by simpa only [h, k, add_zero] using D_triangle x y z) (D_nonneg ..)

omit [StateSpace.Facts] in
theorem Admissible.D_self (hx : Admissible x) : D x x = 0 := hx.self_id

omit [StateSpace.Facts] in
theorem Admissible.equivalent (hx : Admissible x) : Equivalent x x := ⟨hx.D_self, hx.D_self⟩

omit [StateSpace.Facts] in
theorem Equivalent.symm (h : Equivalent x y) : Equivalent y x := ⟨h.ge, h.le⟩

theorem Equivalent.trans (h : Equivalent x y) (k : Equivalent y z) : Equivalent x z :=
  ⟨D_trans h.le k.le, D_trans k.ge h.ge⟩

theorem Equivalent.length_eq (h : Equivalent x y) : length x = length y := by
  rw [← sub_eq_zero, ← D_sub, h.le, h.ge, sub_self]

theorem Equivalent.D_left (h : Equivalent x y) (z : StateFamily B X) : D x z = D y z := by
  apply le_antisymm
  · simpa [h.le] using D_triangle x y z
  · simpa [h.ge] using D_triangle y x z

theorem Equivalent.D_right (h : Equivalent x y) (z : StateFamily B X) : D z x = D z y := by
  apply le_antisymm
  · simpa [h.ge] using D_triangle z y x
  · simpa [h.le] using D_triangle z x y

private def setoid (B : ScaledFamily ι) (X : ι → Type) [∀ i, AddCommGroup (X i)] :
    Setoid {x : StateFamily B X // x.Admissible} where
  r x y := Equivalent x.val y.val
  iseqv := ⟨fun x => x.2.equivalent, Equivalent.symm, Equivalent.trans⟩

end StateFamily

/-- The quotient of admissible families by mutual domination. -/
def LimitState {ι : Type*} (B : ScaledFamily ι) (X : ι → Type) [∀ i, AddCommGroup (X i)]
    [∀ i, Alphabet (X i)] [StateSpace.Facts] :=
  Quotient (StateFamily.setoid B X)

variable {ι : Type*} {B : ScaledFamily ι} {X Y : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

open Classical in
/-- Class of an admissible family, with the zero anchor as default. -/
def StateFamily.obj (x : StateFamily B X) : LimitState B X :=
  Quotient.mk _ (if h : x.Admissible then ⟨x, h⟩ else ⟨_, StateFamily.live_anchor B X 0⟩)

/-- Representative. -/
structure StateFamily.Represents (x : StateFamily B X) (a : LimitState B X) : Prop where
  live : x.Admissible
  eq : x.obj = a

/-- A chosen admissible representative. -/
def LimitState.rep (a : LimitState B X) : StateFamily B X := (Quotient.out a).1

theorem StateFamily.Admissible.represents {x : StateFamily B X} (hx : x.Admissible) : x.Represents x.obj := ⟨hx, rfl⟩

namespace StateFamily

variable {x y : StateFamily B X} {a b : LimitState B X}

private theorem Admissible.obj_eq_mk (hx : x.Admissible) :
    x.obj = (Quotient.mk (setoid B X) ⟨x, hx⟩ : LimitState B X) := by
  rw [obj, dite_eq_left hx]

theorem Represents.eq_iff (hx : x.Represents a) (hy : y.Represents b) :
    a = b ↔ x.Equivalent y := by
  rw [← hx.eq, ← hy.eq, hx.live.obj_eq_mk, hy.live.obj_eq_mk]
  exact ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem Represents.equivalent (hx : x.Represents a) (hy : y.Represents a) : x.Equivalent y :=
  (hx.eq_iff hy).mp rfl

theorem Represents.congr (hx : x.Represents a) (hy : y.Admissible) (h : y.Equivalent x) : y.Represents a :=
  ⟨hy, (hy.represents.eq_iff hx).mpr h⟩

end StateFamily

namespace LimitState

theorem live_rep (a : LimitState B X) : a.rep.Admissible :=
  (Quotient.out a).2

@[simp] theorem obj_rep (a : LimitState B X) : a.rep.obj = a := by
  rw [a.live_rep.obj_eq_mk]
  exact Quotient.out_eq a

theorem represents (a : LimitState B X) : a.rep.Represents a :=
  ⟨a.live_rep, a.obj_rep⟩

@[expose] section

def anchor (B : ScaledFamily ι) (X : ι → Type) [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    (t : ℝ) : LimitState B X :=
  (StateFamily.anchor B X t).obj

instance : Nonempty (LimitState B X) := ⟨anchor B X 0⟩

def length (a : LimitState B X) := a.rep.length

/-- Macroscopic shear defect. Use with quasi-additive f to ensure well-definedness. -/
def defect (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :=
  StateFamily.defect f a.rep b.rep

theorem defect_rep (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :
    StateFamily.defect f a.rep b.rep = defect f a b := rfl

def D (target source : LimitState B X) := defect (fun _ => id) source target

/-- Squared distance. -/
def sq (a b : LimitState B X) := StateFamily.sq a.rep b.rep

theorem sq_rep (a b : LimitState B X) : StateFamily.sq a.rep b.rep = sq a b := rfl

theorem D_def (a b : LimitState B X) : D a b = defect (fun _ => id) b a := rfl

@[simp] theorem D_self (a : LimitState B X) : D a a = 0 := a.live_rep.D_self

instance : PartialOrder (LimitState B X) where
  le a b := D a b = 0
  le_refl := D_self
  le_trans _ _ _ := StateFamily.D_trans
  le_antisymm a b h k := (a.represents.eq_iff b.represents).mpr ⟨h, k⟩

theorem le_def {a b : LimitState B X} : a ≤ b ↔ D a b = 0 := Iff.rfl

/-- Temperature bounds in the object order. -/
structure Band (l u : ℝ) (a : LimitState B X) : Prop where
  ordered : l ≤ u
  lower : anchor B X l ≤ a
  upper : a ≤ anchor B X u

end
end LimitState

namespace StateFamily

variable {x y : StateFamily B X} {a b : LimitState B X} {l u : ℝ}

variable (B X) in
theorem represents_anchor (t : ℝ) :
    (anchor B X t).Represents (LimitState.anchor B X t) :=
  (live_anchor B X t).represents

variable (B X) in
@[simp] theorem obj_anchor (t : ℝ) :
    (anchor B X t).obj = LimitState.anchor B X t := rfl

theorem Represents.length_eq (hx : x.Represents a) :
    x.length = a.length :=
  (hx.equivalent a.represents).length_eq

theorem Represents.D_eq (hx : x.Represents a) (hy : y.Represents b) :
    D x y = LimitState.D a b :=
  ((hx.equivalent a.represents).D_left _).trans ((hy.equivalent b.represents).D_right _)

theorem Represents.le_iff (hx : x.Represents a) (hy : y.Represents b) :
    a ≤ b ↔ D x y = 0 := by rw [LimitState.le_def, hx.D_eq hy]

theorem Represents.band (hx : x.Represents a) (h : Caps l u x) : LimitState.Band l u a where
  ordered := h.ordered
  lower := ((represents_anchor B X l).le_iff hx).mpr
    (defect_eq_zero_of_caps _ h.lower (caps_anchor B X le_rfl le_rfl).upper)
  upper := (hx.le_iff (represents_anchor B X u)).mpr
    (defect_eq_zero_of_caps _ (caps_anchor B X le_rfl le_rfl).lower h.upper)

end StateFamily

namespace LimitState

variable {a b : LimitState B X}

theorem defect_nonneg (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :
    0 ≤ defect f a b :=
  StateFamily.defect_nonneg ..

theorem D_nonneg (a b : LimitState B X) : 0 ≤ D a b := defect_nonneg ..

theorem D_triangle (a b c : LimitState B X) : D a c ≤ D a b + D b c :=
  StateFamily.D_triangle ..

theorem D_sub (a b : LimitState B X) : D a b - D b a = a.length - b.length :=
  StateFamily.D_sub ..

theorem D_of_le (h : a ≤ b) : D b a = b.length - a.length := by
  simpa only [le_def.mp h, sub_zero] using D_sub b a

theorem length_mono (h : a ≤ b) : a.length ≤ b.length :=
  sub_nonneg.mp (by rw [← D_of_le h]; exact D_nonneg ..)

theorem eq_of_length_le (h : a ≤ b) (l : b.length ≤ a.length) : a = b :=
  le_antisymm h (le_def.mpr (by rw [D_of_le h, le_antisymm l (length_mono h), sub_self]))

theorem length_strictMono : StrictMono (length (B := B) (X := X)) :=
  fun _ _ h => lt_of_not_ge (fun l => h.ne (eq_of_length_le h.le l))

theorem D_mono_left (h : a ≤ b) (c : LimitState B X) : D a c ≤ D b c := by
  simpa only [le_def.mp h, zero_add] using D_triangle a b c

theorem D_anti_right (h : a ≤ b) (c : LimitState B X) : D c b ≤ D c a := by
  simpa only [le_def.mp h, add_zero] using D_triangle c a b

variable (B X) in
@[simp] theorem length_anchor (t : ℝ) :
    length (anchor B X t) = algebraMap ℝ _ t * B.mass X := by
  rw [← (StateFamily.represents_anchor B X t).length_eq, StateFamily.length_anchor]

theorem anchor_mono {s t : ℝ} (h : s ≤ t) : anchor B X s ≤ anchor B X t :=
  ((StateFamily.represents_anchor B X t).band (StateFamily.caps_anchor B X h le_rfl)).lower

theorem Band.enlarge {l u l' u' : ℝ} (h : Band l u a) (hl : l' ≤ l) (hu : u ≤ u') :
    Band l' u' a :=
  ⟨hl.trans (h.ordered.trans hu), (anchor_mono hl).trans h.lower,
    h.upper.trans (anchor_mono hu)⟩

variable (B X) in
theorem band_anchor {l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    Band l u (anchor B X t) :=
  ⟨hl.trans hu, anchor_mono hl, anchor_mono hu⟩

theorem exists_band (a : LimitState B X) : ∃ l u, Band l u a := by
  obtain ⟨_, _, h⟩ := a.live_rep.bounded
  exact ⟨_, _, a.represents.band h⟩

theorem exists_band_pair (a : LimitState B X) (b : LimitState B Y) :
    ∃ l u, Band l u a ∧ Band l u b := by
  obtain ⟨_, _, hx, hy⟩ := a.live_rep.bounded.pair b.live_rep.bounded
  exact ⟨_, _, a.represents.band hx, b.represents.band hy⟩

end LimitState

namespace StateFamily

theorem Represents.unique {x y : StateFamily B X} {a b : LimitState B X} (hx : x.Represents a) (hy : y.Represents b)
    (h : x = y) : a = b := by rw [← hx.eq, ← hy.eq, h]

/-! StateFamily data can often be changed eventually. -/

variable {x y : StateFamily B X}

omit [StateSpace.Facts] [∀ i, Alphabet (X i)] in
theorem Admissible.congr (hx : x.Admissible) (h : ∀ᶠ i in B.U, x i = y i) : y.Admissible := by
  obtain ⟨l, u, hc⟩ := hx.bounded
  have key (f : ∀ i, X i → X i) : defect f y y = defect f x x :=
    B.eval_congr (h.mono fun _ e => by rw [e])
  exact ⟨⟨l, u, (h.and hc).mono fun _ ⟨e, c⟩ => e ▸ c⟩,
    (key _).trans hx.self_id, (key _).trans hx.self_neg⟩

theorem Represents.congr_eventually {a : LimitState B X} (hx : x.Represents a)
    (h : ∀ᶠ i in B.U, x i = y i) : y.Represents a := by
  refine hx.congr (hx.live.congr h) ⟨?_, ?_⟩ <;>
    rw [← hx.live.D_self] <;>
    exact B.eval_congr (h.mono fun _ e => by rw [e])

end StateFamily
