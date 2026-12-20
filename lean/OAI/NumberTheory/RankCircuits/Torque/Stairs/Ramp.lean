/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Tooth

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Stairs

open NSA Growth ScaleSeq HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable (tail : ℝˢ → V.Sub) (P : V.Flag)

structure Follows : Prop where
  on : P.On (grid G)
  right (i) : P.cut ((grid G).right i) = tail (frac i)

structure Fair : Prop extends Follows tail P where
  bell (i) : (tail (frac i)).dim = wish i * V.dim

def Nested :=
  ∀ ⦃r q⦄, StairFrac r → StairFrac q → r ≤ q → tail q ≤ tail r

open Classical in
def nest (i : (grid G).cell) : V.Sub :=
  ⋁ₕ j : (grid G).cell, if frac i ≤ frac j then tail (frac j) else ⊥

@[legal] lemma legal_nest : Legal (@nest G _ C) := by unfold nest; legal

lemma nest_le {i : (grid G).cell} {u}
    (l : Legal tail := by legal) :
    nest tail i ≤ u ↔ ∀ j : (grid G).cell, frac i ≤ frac j → tail (frac j) ≤ u := by
  rw [nest,Sub.join_le_iff]
  refine forall_congr' fun j => ?_
  split <;> simp_all

lemma nest_nested (l : Legal tail) : Flag.Nested (nest tail) := by
  intro i j h
  apply (nest_le tail).mpr
  intro k hk
  exact (nest_le tail (i := i)).mp le_rfl k ((frac_mono h.le).trans hk)

/-- Total (legal) constructor for nested tails. -/
def ramp (l : Legal tail := by legal) : V.Flag :=
  Flag.steps (grid G) (nest tail) (nest_nested tail l)

@[legal] lemma legal_ramp : Legal (@ramp G _ C) := by unfold ramp; legal

lemma on_ramp (l) : (ramp tail l).On (grid G) := Flag.steps_on ..

variable {tail P}

lemma Nested.follows (h : Nested tail) (l : Legal tail := by legal) :
    Follows tail (ramp tail l) := by
  refine ⟨on_ramp .., fun i => ?_⟩
  rw [ramp,Flag.steps_cut_right]
  exact le_antisymm ((nest_le tail).mpr fun j => h (part i) (part j))
    ((nest_le tail (i := i)).mp le_rfl i le_rfl)

lemma Nested.fair (h : Nested tail)
    (d : ∀ r, StairFrac r → (tail r).dim = (1-G.res r)*V.dim)
    (l : Legal tail := by legal) : Fair tail (ramp tail l) :=
  ⟨h.follows, fun i => d _ (part i)⟩

lemma Follows.cell (h : Follows tail P) {i t} (m : (grid G).Has i t) :
    P.cut t = tail (frac i) := (h.on.cell m).trans (h.right i)

lemma box_of_on (h : P.On (grid G)) : P.box (1/2) := by simpa using h.within

lemma Follows.box (h : Follows tail P) : P.box (1/2) := box_of_on h.on

lemma box_ramp {l} : (ramp tail l).box (1/2) := box_of_on (on_ramp ..)

variable (G) (x y : ℝˢ)

open Classical in
def point : ℝˢ :=
  if h : (grid G).Inside x then frac ((grid G).cellAt x h)
  else if x ≤ (grid G).lo then 0 else 1

variable {G x y}

lemma point_of {i} (h : (grid G).Has i x) : point G x = frac i := by
  simp [point,dite_eq_left h.inside,h.cellAt]

lemma point_low (h : x ≤ (grid G).lo) : point G x = 0 := by
  have n : ¬(grid G).Inside x := fun k => h.not_gt k.1
  rw [point,dite_eq_right n,ite_eq_left h]

lemma point_high (h : (grid G).hi < x) : point G x = 1 := by
  have n : ¬(grid G).Inside x := fun k => h.not_ge k.2
  rw [point,dite_eq_right n,ite_eq_right (((grid G).lo_le_hi.trans_lt h).not_ge)]

lemma point_mem (G : Scale) (x : ℝˢ) : 0 ≤ point G x ∧ point G x ≤ 1 := by
  unfold point; split
  · exact ⟨(part _).1.le,(part _).2.le⟩
  · split <;> simp

lemma point_mono (G : Scale) : Monotone (point G) := by
  intro x y e
  rcases (grid G).cases x with h|h|⟨i,h⟩
  · rw [point_low h]; exact (point_mem ..).1
  · rw [point_high h,point_high (h.trans_le e)]
  rw [point_of h]
  rcases (grid G).cases y with k|k|⟨j,k⟩
  · exact (h.inside.1.not_ge (e.trans k)).elim
  · rw [point_high k]
    exact (part i).2.le
  rw [point_of k]
  exact frac_mono (h.mono k e)

lemma point_speed (G : Scale) (x : ℝˢ) :
    (point G x < 1 → x + 1/2 - step G/2 ≤ point G x) ∧
    (0 < point G x → point G x ≤ x + 1/2 + step G/2) := by
  have pos : 0 < step G := by trop
  rcases (grid G).cases x with h|h|⟨i,h⟩
  · rw [point_low h]; rw [lo] at h
    constructor <;> intro p <;> linarith
  · rw [point_high h]; rw [hi] at h
    constructor <;> intro p <;> linarith
  rw [point_of h]
  have w := width i
  unfold Grain.width at w
  constructor <;> intro <;> linarith [(frac_spec i).1,h.1,h.2]

lemma speed (h : point G x < point G y) :
    x < y ∧ point G y - point G x ≤ y - x + step G := by
  exact ⟨(point_mono G).reflect_lt h, by
    linarith [(point_speed G x).1 (h.trans_le (point_mem ..).2),
      (point_speed G y).2 ((point_mem ..).1.trans_lt h)]⟩

lemma Follows.cases (h : Follows tail P) (x : ℝˢ) :
    (point G x = 0 ∧ P.cut x = ⊤) ∨ (point G x = 1 ∧ P.cut x = ⊥) ∨
    (StairFrac (point G x) ∧ P.cut x = tail (point G x)) := by
  rcases (grid G).cases x with k|k|⟨i,k⟩
  · exact .inl ⟨point_low k,h.on.low k⟩
  · exact .inr (.inl ⟨point_high k,h.on.high k⟩)
  rw [point_of k]
  exact .inr (.inr ⟨part i,h.cell k⟩)

lemma Follows.used (h : Follows tail P) (i) : tail (frac i) = P.cut ((grid G).right i) :=
  (h.right i).symm

end OAI.NumberTheory.RankCircuits.Stairs
