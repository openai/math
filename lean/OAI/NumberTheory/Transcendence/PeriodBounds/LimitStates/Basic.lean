module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Scale
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

variable [Digit]

open Filter
open scoped Alphabet unitInterval

@[expose] section

/-- Macroscopic setup: a family of arenas along an ultrafilter at a chosen scale. -/
structure Batch (ι : Type*) extends Scale ι where
  arena : ι → Arena

variable {ι : Type*}

/-- An arbitrary sequence of states in the batch. -/
abbrev Raw (B : Batch ι) (X : ι → Type) := ∀ i, B.arena i (X i)

namespace Batch

variable (B : Batch ι)

/-- L: macroscopic log-size. -/
def mass (X : ι → Type) : Ht B.U := B.eval fun i => width (X i)

theorem mass_nonneg (X : ι → Type) : 0 ≤ B.mass X :=
  B.eval_nonneg (Eventually.of_forall fun _ => width_nonneg _)

@[simp] theorem mass_prod (X Y : ι → Type) [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] :
    B.mass (fun i => X i × Y i) = B.mass X + B.mass Y := by
  simp [mass, Scale.eval_add]

end Batch

namespace Raw

variable {B : Batch ι} {X Y : ι → Type}

theorem alphabet (x : Raw B X) : ∀ i, Alphabet (X i) :=
  fun i => (B.arena i).alphabet (x i)

def anchor (B : Batch ι) (X : ι → Type) [∀ i, Alphabet (X i)] (t : ℝ) :
    Raw B X :=
  fun i => (B.arena i).anchor (X i) t

def length (x : Raw B X) : Ht B.U :=
  B.eval fun i => (B.arena i).length (x i)

def sq (x y : Raw B X) : Ht B.U := B.eval fun i => dist (x i) (y i) ^ 2

def defect [∀ i, AddCommGroup (Y i)] (f : ∀ i, X i → Y i)
    (x : Raw B X) (y : Raw B Y) : Ht B.U :=
  B.eval fun i => Arena.defect (f i) (x i) (y i)

variable [∀ i, AddCommGroup (X i)]

def D (target source : Raw B X) := defect (fun _ => id) source target

/-- Actual temperature caps in each finite arena, ultrafilter-eventually. -/
def Caps (l u : ℝ) (x : Raw B X) : Prop :=
  ∀ᶠ i in B.U, Arena.Caps l u (x i)

def Bounded (x : Raw B X) : Prop := ∃ l u, Caps l u x

/-- Criterion to qualify as an object. -/
structure Live (x : Raw B X) : Prop where
  bounded : Bounded x
  self_id : defect (fun _ => id) x x = 0
  self_neg : defect (fun _ a => -a) x x = 0

/-- Would-be order equality. -/
structure Tie (x y : Raw B X) : Prop where
  le : D x y = 0
  ge : D y x = 0

end Raw

end

namespace Raw

variable {ι : Type*} {B : Batch ι} {X Y : ι → Type}

theorem length_anchor [∀ i, Alphabet (X i)] (B : Batch ι) (t : ℝ) :
    length (anchor B X t) = algebraMap ℝ _ t * B.mass X := by
  simp only [length, anchor, Arena.length_anchor, Scale.eval_const_mul, Batch.mass]

variable [Arena.Facts]

section
variable [∀ i, AddCommGroup (Y i)]

theorem defect_nonneg (f : ∀ i, X i → Y i) (x : Raw B X) (y : Raw B Y) :
    0 ≤ defect f x y :=
  B.eval_nonneg (Eventually.of_forall fun _ => Arena.defect_nonneg ..)

theorem defect_eq_zero_of_caps (f : ∀ i, X i → Y i) {x : Raw B X} {y : Raw B Y}
    {t : ℝ} (hx : ∀ᶠ i in B.U, Arena.Lower t (x i)) (hy : ∀ᶠ i in B.U, Arena.Upper t (y i)) :
    defect f x y = 0 := by
  rw [defect, ← Scale.eval_zero]
  exact B.eval_congr ((hx.and hy).mono fun _ h => Arena.defect_eq_zero_of_caps _ h.1 h.2)

end

variable [∀ i, AddCommGroup (X i)]

variable {x y z : Raw B X} {l u : ℝ}

omit [Arena.Facts] in
theorem Caps.ordered (h : Caps l u x) : l ≤ u :=
  h.exists.choose_spec.ordered

omit [Arena.Facts] in
theorem Caps.lower (h : Caps l u x) : ∀ᶠ i in B.U, Arena.Lower l (x i) :=
  h.mono fun _ h => h.lower

omit [Arena.Facts] in
theorem Caps.upper (h : Caps l u x) : ∀ᶠ i in B.U, Arena.Upper u (x i) :=
  h.mono fun _ h => h.upper

theorem Caps.enlarge (h : Caps l u x) {l' u' : ℝ} (hl : l' ≤ l) (hu : u ≤ u') :
    Caps l' u' x :=
  h.mono fun _ h => h.mono hl hu

theorem Bounded.pair [∀ i, AddCommGroup (Y i)] {y : Raw B Y}
    (hx : Bounded x) (hy : Bounded y) : ∃ l u, Caps l u x ∧ Caps l u y := by
  obtain ⟨_, _, hx⟩ := hx
  obtain ⟨_, _, hy⟩ := hy
  exact ⟨_, _, hx.enlarge (min_le_left ..) (le_max_left ..),
    hy.enlarge (min_le_right ..) (le_max_right ..)⟩

section
variable (B X) [∀ i, Alphabet (X i)]

theorem caps_anchor {t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    Caps l u (anchor B X t) :=
  Eventually.of_forall fun _ => Arena.caps_anchor _ hl hu

theorem live_anchor (t : ℝ) : Live (anchor B X t) :=
  let h := caps_anchor B X (le_refl t) (le_refl t)
  ⟨⟨_, _, h⟩, defect_eq_zero_of_caps _ h.lower h.upper, defect_eq_zero_of_caps _ h.lower h.upper⟩

end

theorem D_nonneg (x y : Raw B X) : 0 ≤ D x y := defect_nonneg ..

theorem D_sub (x y : Raw B X) :
    D x y - D y x = length x - length y := by
  simp only [D, defect, length, ← Scale.eval_sub]
  exact B.eval_congr (Eventually.of_forall fun _ => Arena.D_sub ..)

theorem D_triangle (x y z : Raw B X) : D x z ≤ D x y + D y z := by
  rw [add_comm]
  simp only [D, defect, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun i =>
    Arena.defect_comp id (AddMonoidHom.id _) (z i) (y i) (x i))

theorem D_trans (h : D x y = 0) (k : D y z = 0) : D x z = 0 :=
  le_antisymm (by simpa only [h, k, add_zero] using D_triangle x y z) (D_nonneg ..)

omit [Arena.Facts] in
theorem Live.D_self (hx : Live x) : D x x = 0 := hx.self_id

omit [Arena.Facts] in
theorem Live.tie (hx : Live x) : Tie x x := ⟨hx.D_self, hx.D_self⟩

omit [Arena.Facts] in
theorem Tie.symm (h : Tie x y) : Tie y x := ⟨h.ge, h.le⟩

theorem Tie.trans (h : Tie x y) (k : Tie y z) : Tie x z :=
  ⟨D_trans h.le k.le, D_trans k.ge h.ge⟩

theorem Tie.length_eq (h : Tie x y) : length x = length y := by
  rw [← sub_eq_zero, ← D_sub, h.le, h.ge, sub_self]

theorem Tie.D_left (h : Tie x y) (z : Raw B X) : D x z = D y z := by
  apply le_antisymm
  · simpa [h.le] using D_triangle x y z
  · simpa [h.ge] using D_triangle y x z

theorem Tie.D_right (h : Tie x y) (z : Raw B X) : D z x = D z y := by
  apply le_antisymm
  · simpa [h.ge] using D_triangle z y x
  · simpa [h.le] using D_triangle z x y

private def setoid (B : Batch ι) (X : ι → Type) [∀ i, AddCommGroup (X i)] :
    Setoid {x : Raw B X // x.Live} where
  r x y := Tie x.val y.val
  iseqv := ⟨fun x => x.2.tie, Tie.symm, Tie.trans⟩

end Raw

/-- Macroscopic objects on label family X: order quotient of live sequences. -/
def Obj {ι : Type*} (B : Batch ι) (X : ι → Type) [∀ i, AddCommGroup (X i)]
    [∀ i, Alphabet (X i)] [Arena.Facts] :=
  Quotient (Raw.setoid B X)

variable {ι : Type*} {B : Batch ι} {X Y : ι → Type}
variable [Arena.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

open Classical in
/-- Interpret a state as an object when live; otherwise junk. -/
def Raw.obj (x : Raw B X) : Obj B X :=
  Quotient.mk _ (if h : x.Live then ⟨x, h⟩ else ⟨_, Raw.live_anchor B X 0⟩)

/-- Representative. -/
structure Raw.Shows (x : Raw B X) (a : Obj B X) : Prop where
  live : x.Live
  eq : x.obj = a

/-- A chosen live representative. -/
def Obj.rep (a : Obj B X) : Raw B X := (Quotient.out a).1

theorem Raw.Live.shows {x : Raw B X} (hx : x.Live) : x.Shows x.obj := ⟨hx, rfl⟩

namespace Raw

variable {x y : Raw B X} {a b : Obj B X}

private theorem Live.obj_eq_mk (hx : x.Live) :
    x.obj = (Quotient.mk (setoid B X) ⟨x, hx⟩ : Obj B X) := by
  rw [obj, dite_eq_left hx]

theorem Shows.eq_iff (hx : x.Shows a) (hy : y.Shows b) :
    a = b ↔ x.Tie y := by
  rw [← hx.eq, ← hy.eq, hx.live.obj_eq_mk, hy.live.obj_eq_mk]
  exact ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem Shows.tie (hx : x.Shows a) (hy : y.Shows a) : x.Tie y :=
  (hx.eq_iff hy).mp rfl

theorem Shows.congr (hx : x.Shows a) (hy : y.Live) (h : y.Tie x) : y.Shows a :=
  ⟨hy, (hy.shows.eq_iff hx).mpr h⟩

end Raw

namespace Obj

theorem live_rep (a : Obj B X) : a.rep.Live :=
  (Quotient.out a).2

@[simp] theorem obj_rep (a : Obj B X) : a.rep.obj = a := by
  rw [a.live_rep.obj_eq_mk]
  exact Quotient.out_eq a

theorem shows (a : Obj B X) : a.rep.Shows a :=
  ⟨a.live_rep, a.obj_rep⟩

@[expose] section

def anchor (B : Batch ι) (X : ι → Type) [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    (t : ℝ) : Obj B X :=
  (Raw.anchor B X t).obj

instance : Nonempty (Obj B X) := ⟨anchor B X 0⟩

def length (a : Obj B X) := a.rep.length

/-- Macroscopic shear defect. Use with quasi-additive f to ensure well-definedness. -/
def defect (f : ∀ i, X i → Y i) (a : Obj B X) (b : Obj B Y) :=
  Raw.defect f a.rep b.rep

theorem defect_rep (f : ∀ i, X i → Y i) (a : Obj B X) (b : Obj B Y) :
    Raw.defect f a.rep b.rep = defect f a b := rfl

def D (target source : Obj B X) := defect (fun _ => id) source target

/-- Squared distance. -/
def sq (a b : Obj B X) := Raw.sq a.rep b.rep

theorem sq_rep (a b : Obj B X) : Raw.sq a.rep b.rep = sq a b := rfl

theorem D_def (a b : Obj B X) : D a b = defect (fun _ => id) b a := rfl

@[simp] theorem D_self (a : Obj B X) : D a a = 0 := a.live_rep.D_self

instance : PartialOrder (Obj B X) where
  le a b := D a b = 0
  le_refl := D_self
  le_trans _ _ _ := Raw.D_trans
  le_antisymm a b h k := (a.shows.eq_iff b.shows).mpr ⟨h, k⟩

theorem le_def {a b : Obj B X} : a ≤ b ↔ D a b = 0 := Iff.rfl

/-- Temperature bounds in the object order. -/
structure Band (l u : ℝ) (a : Obj B X) : Prop where
  ordered : l ≤ u
  lower : anchor B X l ≤ a
  upper : a ≤ anchor B X u

end
end Obj

namespace Raw

variable {x y : Raw B X} {a b : Obj B X} {l u : ℝ}

variable (B X) in
theorem shows_anchor (t : ℝ) :
    (anchor B X t).Shows (Obj.anchor B X t) :=
  (live_anchor B X t).shows

variable (B X) in
@[simp] theorem obj_anchor (t : ℝ) :
    (anchor B X t).obj = Obj.anchor B X t := rfl

theorem Shows.length_eq (hx : x.Shows a) :
    x.length = a.length :=
  (hx.tie a.shows).length_eq

theorem Shows.D_eq (hx : x.Shows a) (hy : y.Shows b) :
    D x y = Obj.D a b :=
  ((hx.tie a.shows).D_left _).trans ((hy.tie b.shows).D_right _)

theorem Shows.le_iff (hx : x.Shows a) (hy : y.Shows b) :
    a ≤ b ↔ D x y = 0 := by rw [Obj.le_def, hx.D_eq hy]

theorem Shows.band (hx : x.Shows a) (h : Caps l u x) : Obj.Band l u a where
  ordered := h.ordered
  lower := ((shows_anchor B X l).le_iff hx).mpr
    (defect_eq_zero_of_caps _ h.lower (caps_anchor B X le_rfl le_rfl).upper)
  upper := (hx.le_iff (shows_anchor B X u)).mpr
    (defect_eq_zero_of_caps _ (caps_anchor B X le_rfl le_rfl).lower h.upper)

end Raw

namespace Obj

variable {a b : Obj B X}

theorem defect_nonneg (f : ∀ i, X i → Y i) (a : Obj B X) (b : Obj B Y) :
    0 ≤ defect f a b :=
  Raw.defect_nonneg ..

theorem D_nonneg (a b : Obj B X) : 0 ≤ D a b := defect_nonneg ..

theorem D_triangle (a b c : Obj B X) : D a c ≤ D a b + D b c :=
  Raw.D_triangle ..

theorem D_sub (a b : Obj B X) : D a b - D b a = a.length - b.length :=
  Raw.D_sub ..

theorem D_of_le (h : a ≤ b) : D b a = b.length - a.length := by
  simpa only [le_def.mp h, sub_zero] using D_sub b a

theorem length_mono (h : a ≤ b) : a.length ≤ b.length :=
  sub_nonneg.mp (by rw [← D_of_le h]; exact D_nonneg ..)

theorem eq_of_length_le (h : a ≤ b) (l : b.length ≤ a.length) : a = b :=
  le_antisymm h (le_def.mpr (by rw [D_of_le h, le_antisymm l (length_mono h), sub_self]))

theorem length_strictMono : StrictMono (length (B := B) (X := X)) :=
  fun _ _ h => lt_of_not_ge (fun l => h.ne (eq_of_length_le h.le l))

theorem D_mono_left (h : a ≤ b) (c : Obj B X) : D a c ≤ D b c := by
  simpa only [le_def.mp h, zero_add] using D_triangle a b c

theorem D_anti_right (h : a ≤ b) (c : Obj B X) : D c b ≤ D c a := by
  simpa only [le_def.mp h, add_zero] using D_triangle c a b

variable (B X) in
@[simp] theorem length_anchor (t : ℝ) :
    length (anchor B X t) = algebraMap ℝ _ t * B.mass X := by
  rw [← (Raw.shows_anchor B X t).length_eq, Raw.length_anchor]

theorem anchor_mono {s t : ℝ} (h : s ≤ t) : anchor B X s ≤ anchor B X t :=
  ((Raw.shows_anchor B X t).band (Raw.caps_anchor B X h le_rfl)).lower

theorem Band.enlarge {l u l' u' : ℝ} (h : Band l u a) (hl : l' ≤ l) (hu : u ≤ u') :
    Band l' u' a :=
  ⟨hl.trans (h.ordered.trans hu), (anchor_mono hl).trans h.lower,
    h.upper.trans (anchor_mono hu)⟩

variable (B X) in
theorem band_anchor {l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    Band l u (anchor B X t) :=
  ⟨hl.trans hu, anchor_mono hl, anchor_mono hu⟩

theorem exists_band (a : Obj B X) : ∃ l u, Band l u a := by
  obtain ⟨_, _, h⟩ := a.live_rep.bounded
  exact ⟨_, _, a.shows.band h⟩

theorem exists_band_pair (a : Obj B X) (b : Obj B Y) :
    ∃ l u, Band l u a ∧ Band l u b := by
  obtain ⟨_, _, hx, hy⟩ := a.live_rep.bounded.pair b.live_rep.bounded
  exact ⟨_, _, a.shows.band hx, b.shows.band hy⟩

end Obj

namespace Raw

theorem Shows.unique {x y : Raw B X} {a b : Obj B X} (hx : x.Shows a) (hy : y.Shows b)
    (h : x = y) : a = b := by rw [← hx.eq, ← hy.eq, h]

/-! Raw data can often be changed eventually. -/

variable {x y : Raw B X}

omit [Arena.Facts] [∀ i, Alphabet (X i)] in
theorem Live.congr (hx : x.Live) (h : ∀ᶠ i in B.U, x i = y i) : y.Live := by
  obtain ⟨l, u, hc⟩ := hx.bounded
  have key (f : ∀ i, X i → X i) : defect f y y = defect f x x :=
    B.eval_congr (h.mono fun _ e => by rw [e])
  exact ⟨⟨l, u, (h.and hc).mono fun _ ⟨e, c⟩ => e ▸ c⟩,
    (key _).trans hx.self_id, (key _).trans hx.self_neg⟩

theorem Shows.congr_eventually {a : Obj B X} (hx : x.Shows a)
    (h : ∀ᶠ i in B.U, x i = y i) : y.Shows a := by
  refine hx.congr (hx.live.congr h) ⟨?_, ?_⟩ <;>
    rw [← hx.live.D_self] <;>
    exact B.eval_congr (h.mono fun _ e => by rw [e])

end Raw
