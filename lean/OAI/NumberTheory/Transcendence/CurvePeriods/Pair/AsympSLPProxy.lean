module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympAdditive

/-!
# A proxy radius argument

We want to use linear programming with a combination of

* exact inequalities between real-valued sequences (along the ultrafilter);
* inequalities modulo various cuts;
* inequalities between cuts themselves.

This file gives a way to use **a single ordinary LP**, on the exact quantities
together with a proxy K(C) for each cut C.

Informally, K(C) lives at the upper edge of the error band allowed by C, in an
extension. Then `C.OK x` amounts to x ≤ K(C), and if this is false, then
x > M K(C) even for a large M. Also C ≤ D implies K(C) ≤ K(D).

Formally, we use a filter of finite test sets. At each test set we can choose
radii simply by taking the maximum acceptable value (including 0 in the tests).
Each LP constraint need then only hold eventually.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP

open Filter Real

abbrev Tests := Finset (Step → ℝ)

abbrev Val := Tests → Fam ℝ

open scoped Classical

def K (C : Cut) (s : Tests) : Fam ℝ :=
  fun [i : Step] => (insert 0 (s.filter fun x => C.OK (fun [j : Step] => x j))).sup'
    (Finset.insert_nonempty ..) (· i)

private theorem okSup (C : Cut) (s : Tests) (h : s.Nonempty)
    (hok : ∀ x ∈ s, C.OK (fun [i : Step] => x i)) :
    C.OK (fun [i : Step] => s.sup' h (· i)) := by
  have he : Ev (fun [i : Step] => ∃ x : s, s.sup' h (· i) = x.val i) := by
    apply always
    intro i
    obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' h (· i)
    exact ⟨⟨x,hx⟩, he⟩
  obtain ⟨x, hx⟩ := ev_exists.mp he
  obtain ⟨y, hy⟩ := ev_constant x
  exact Cut.congr ((hx.and hy).mono fun i ⟨he,h⟩ => (he.trans (congrArg (·.val i) h)).symm)
    (hok _ y.property)

theorem okK (C : Cut) (s : Tests) : C.OK (K C s) := by
  apply okSup
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact C.const 0
  · exact (Finset.mem_filter.mp hx).2

variable {C D : Cut} {x : Fam ℝ}

theorem kMono (h : C ≤ D) (s : Tests) : Ev (K C s ≤ K D s) := by
  apply always
  intro i
  apply Finset.sup'_mono
  gcongr
  exact h _

theorem kUpper (h : C.OK x) : ∀ᶠ s : Tests in atTop, Ev (x ≤ K C s) := by
  filter_upwards [eventually_finset_mem_atTop (@x)] with s hs
  apply always
  intro i
  refine Finset.le_sup' (fun y : Step → ℝ => y i) (b := @x) ?_
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hs, h⟩)

theorem kLower (h : ¬ C.OK x) (M : ℝ) (hM : 0 ≤ M) (s : Tests) :
    Ev (M * K C s < x) := by
  by_contra! he
  exact h (C.mono he (Cut.mul_nonneg hM (okK ..)))

theorem kSep (h : ¬ C ≤ D) (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ s : Tests in atTop, Ev (M * K D s < K C s) := by
  change ¬ ∀ x : Fam ℝ, C.OK x → D.OK x at h
  push Not at h
  obtain ⟨x, hx, hx'⟩ := h
  filter_upwards [kUpper hx] with s hs
  exact ((kLower hx' M hM s).and hs).mono fun _ hi => hi.1.trans_le hi.2

/-! ## Interface to linear certificates -/

/-- Large margin in the proxy trick (no special mathematical significance). -/
def margin : ℝ := 1099511627776

theorem marginPos : 0 < margin := by unfold margin; norm_num

def GE (x : Val) : Prop := ∀ᶠ s in atTop, Ev (0 ≤ x s)
def GT (x : Val) : Prop := ∀ᶠ s in atTop, Ev (0 < x s)
def EZ (x : Val) : Prop := ∀ᶠ s in atTop, Ev (x s = 0)

def add (x y : Val) : Val := fun s => x s + y s
def neg (x : Val) : Val := fun s => -(x s)
def scale (a : ℝ) (x : Val) : Val := fun s => a * x s

def sub (x y : Fam ℝ) : Val := fun _ => x-y

def upper (C : Cut) (x : Fam ℝ) : Val := fun s => K C s - x
def lower (C : Cut) (x : Fam ℝ) : Val := fun s => x - margin * K C s

def incline (C D : Cut) : Val := fun s => K D s - K C s
def sep (C D : Cut) : Val := fun s => K C s - margin * K D s

/-- Kernel reductions on linear combinations of certified rows.
Rows can be weak (GE), strict (GT), or equational (EZ). -/
theorem gtGe (x : Val) (h : GT x) : GE x :=
  h.mono fun _ hx => hx.mono fun _ hi => hi.le

theorem ezGe (x : Val) (h : EZ x) : GE x :=
  h.mono fun _ hx => hx.mono fun _ hi => hi.ge

theorem ezNeg (x : Val) (h : EZ x) : GE (neg x) :=
  h.mono fun _ hx => hx.mono fun _ hi => neg_nonneg.mpr hi.le

theorem geAdd (x y : Val) (hx : GE x) (hy : GE y) : GE (add x y) :=
  (hx.and hy).mono fun _ h => (h.1.and h.2).mono fun _ hi => add_nonneg hi.1 hi.2

theorem gtAdd (x y : Val) (hx : GT x) (hy : GE y) : GT (add x y) :=
  (hx.and hy).mono fun _ h =>
    (h.1.and h.2).mono fun _ hi => add_pos_of_pos_of_nonneg hi.1 hi.2

theorem geScale (a : ℝ) (x : Val) (ha : 0 < a) (hx : GE x) : GE (scale a x) :=
  hx.mono fun _ h => h.mono fun _ hi => mul_nonneg ha.le hi

theorem gtScale (a : ℝ) (x : Val) (ha : 0 < a) (hx : GT x) : GT (scale a x) :=
  hx.mono fun _ h => h.mono fun _ hi => mul_pos ha hi

theorem ezScale (a : ℝ) (x : Val) (hx : EZ x) : EZ (scale a x) :=
  hx.mono fun _ h => h.mono fun _ hi => mul_eq_zero_of_right a hi

theorem close (x : Val) (h : GT x) (hz : ∀ s [Step], x s = 0) : False := by
  obtain ⟨s, hs⟩ := h.exists
  obtain ⟨i, hi⟩ := hs.exists
  exact hi.ne' (hz s)

/-! ## LP rows

The atomic sentences are of the following kinds.

1. `Ev (x ≤ y)`
2. `Ev (x ≠ y)` (no LP row in positive polarity)
3. `C.OK x`
4. `C ≤ D`

Here x and y are real-valued families. Input facts and semantic reasoning
rules will be expressed as propositional combinations of atomic sentences.
-/

abbrev ELe (x y : Fam ℝ) : Prop := Ev (x ≤ y)
abbrev ENe (x y : Fam ℝ) : Prop := Ev (x ≠ y)
abbrev Incl (C D : Cut) : Prop := C ≤ D

theorem leRow (x y : Fam ℝ) (h : ELe x y) : GE (sub y x) :=
  .of_forall fun _ => h.mono fun _ hi => sub_nonneg.mpr hi

theorem notLeRow (x y : Fam ℝ) (h : ¬ ELe x y) : GT (sub x y) :=
  .of_forall fun _ => (ev_not.mpr h).mono fun _ hi => sub_pos.mpr (not_le.mp hi)

theorem notNeRow (x y : Fam ℝ) (h : ¬ ENe x y) : EZ (sub x y) :=
  .of_forall fun _ => (ev_not.mpr h).mono fun _ hi => sub_eq_zero.mpr (not_not.mp hi)

theorem okRow (C : Cut) (x : Fam ℝ) (h : C.OK x) : GE (upper C x) :=
  (kUpper h).mono fun _ hs => hs.mono fun _ hi => sub_nonneg.mpr hi

theorem notOkRow (C : Cut) (x : Fam ℝ) (h : ¬ C.OK x) : GT (lower C x) :=
  .of_forall fun s => (kLower h _ marginPos.le s).mono fun _ hi => sub_pos.mpr hi

theorem inclRow (C D : Cut) (h : C ≤ D) : GE (incline C D) :=
  .of_forall fun s => (kMono h s).mono fun _ hi => sub_nonneg.mpr hi

theorem notInclRow (C D : Cut) (h : ¬ C ≤ D) : GT (sep C D) :=
  (kSep h _ marginPos.le).mono fun _ hs => hs.mono fun _ hi => sub_pos.mpr hi

/-- A positive static multiplier `a` can be applied to an ordinary inequality.
For a cut predicate it can be applied before forming the row, i.e. multiplied
into the expression without scaling the proxy radius. -/
def times (a : ℝ) (x : Fam ℝ) : Fam ℝ := a*x

theorem okTimes (a : ℝ) (C : Cut) (x : Fam ℝ) (ha : 0 < a)
    (h : C.OK x) : GE (upper C (times a x)) :=
  okRow _ _ (Cut.mul_nonneg ha.le h)

theorem notOkTimes (a : ℝ) (C : Cut) (x : Fam ℝ) (ha : 0 < a)
    (h : ¬ C.OK x) : GT (lower C (times a x)) :=
  notOkRow _ _ fun he => h (Cut.congr
    (always (inv_mul_cancel_left₀ ha.ne' x))
    (Cut.mul_nonneg (inv_pos.mpr ha).le he))

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP
