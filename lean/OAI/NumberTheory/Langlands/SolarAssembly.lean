module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Calibration

/-!
# Detector design
-/

@[expose] public section

noncomputable section

/-!
## The blade guards
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Analysis.Langlands.Square
open scoped RealInnerProductSpace

set_option backward.isDefEq.respectTransparency.types false in
inductive Guard
  | roof
  | floor
  | cap
  | plus
  | minus
  deriving DecidableEq, Fintype

namespace Blade
variable (b : Blade)

/-- Guard functions before vertical shrink. -/
def guard : Guard → ℂ → ℝ
  | .roof, z => b.u z
  | .floor, z => b.n * (b.u z - b.a)
  | .cap, z => b.n * (b.c - b.u z)
  | .plus, z => b.n * (b.u z + b.v z)
  | .minus, z => b.n * (b.u z - b.v z)

lemma rim_guards (z : ℂ) : b.rim z = min (b.guard .roof z)
    (min (min (b.guard .floor z) (b.guard .cap z))
      (min (b.guard .plus z) (b.guard .minus z))) := by
  simp only [rim, guard, mul_min_of_nonneg _ _ b.n_pos.le]

lemma rim_le_guard (i : Guard) (z : ℂ) : b.rim z ≤ b.guard i z := by
  rw [b.rim_guards]
  cases i <;> simp

lemma exists_guard_eq (z : ℂ) : ∃ i, b.guard i z = b.rim z := by
  by_contra! h
  have hlt (i) := (b.rim_le_guard i z).lt_of_ne (Ne.symm (h i))
  apply lt_irrefl (b.rim z)
  conv => rhs; rw [b.rim_guards]
  simp only [lt_min_iff, hlt, and_self]

def axisGuard : Guard → ℂ
  | .roof => axis b.face
  | .floor => b.n • axis b.face
  | .cap => b.n • (-axis b.face)
  | .plus => b.n • (axis b.face + axis (b.face+1))
  | .minus => b.n • (axis b.face - axis (b.face+1))

def axisF := b.w⁻¹ • axis b.face
def axisG := -(b.w⁻¹ • axis b.face)

lemma guard_aff (i : Guard) (z : ℂ) :
    ⟪b.axisGuard i, z⟫ + b.guard i 0 = b.guard i z := by
  cases i <;> simp only [axisGuard, guard, u, v, proj, inner_zero_right,
    real_inner_smul_left, inner_neg_left, inner_add_left, inner_sub_left] <;> ring

lemma F_aff (z : ℂ) : ⟪b.axisF, z⟫ + b.F 0 = b.F z := by
  simp only [axisF, F, u, proj, inner_zero_right, real_inner_smul_left]
  ring

lemma G_aff (z : ℂ) : ⟪b.axisG, z⟫ + b.G 0 = b.G z := by
  simp only [axisG, G, u, proj, inner_zero_right, inner_neg_left, real_inner_smul_left]
  ring

lemma F_lt : b.F 0 < -b.a := by
  have : b.F 0 + b.a < 0 := by
    rw [b.F_eq]
    refine div_neg_of_neg_of_pos ?_ b.w_pos
    simpa [u, proj] using b.lo_pos
  linarith

lemma G_gt : -b.a < b.G 0 := by
  rw [neg_lt_iff_pos_add, b.G_eq]
  refine div_pos ?_ b.w_pos
  simpa [u, proj] using (b.a_pos.trans b.a_lt).trans b.hi_gt

lemma guard_gt (i : Guard) : -b.a < b.θ * b.guard i 0 := by
  cases i <;> simp [guard, u, v, proj, b.a_pos]
  · rw [← mul_assoc, θ, div_mul_cancel₀ _ b.n_pos.ne']
    linarith [b.a_pos]
  · exact (neg_neg_of_pos b.a_pos).trans (mul_pos b.θ_pos
      (mul_pos b.n_pos (b.a_pos.trans b.a_lt)))

end Blade
end OAI.NumberTheory.Langlands.WeightMonodromy.Solar

/-!
## Detector placement
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Bose
open scoped RealInnerProductSpace

structure Pointer where
  run : ℝ
  z : ℂ
  fee : ℝ

namespace Pointer
variable (a : Pointer)

/-- Seam coordinate multiplied by T. -/
def loc (T : ℝ) : Space := pt (T * a.run) a.z

def read (p : Glass) := -a.run * p.1 + (⟪a.z,p.2⟫ + a.fee)

lemma read_eq (T c : ℝ) (p : Space) :
    aff (a.loc T, c) p = a.read (lens T p) + (c - a.fee) := by
  have h : ⟪a.loc T,p⟫ = T * a.run * p.fst + ⟪a.z,p.snd⟫ := inner_pt _ _ _ _
  rw [aff, h, read, lens_fst, lens_snd]
  ring

lemma read_zero : a.read 0 = a.fee := by simp [read]

@[fun_prop] lemma continuous_read : Continuous a.read := by unfold read; fun_prop

end Pointer

inductive Arm
  | primary
  | guard (i : Guard)
  deriving DecidableEq, Fintype

def Arm.bonus : Arm → Tilt → ℝ
  | .primary, _ => 0
  | .guard _, t => t.gift

lemma Arm.bonus_zero (i : Arm) : i.bonus 0 = 0 := by cases i <;> rfl

lemma Arm.bonus_nonneg (i : Arm) {t} (h : Tilt.Safe t) : 0 ≤ i.bonus t := by
  cases i
  · exact le_rfl
  · exact h.gift

def Arm.all : List Arm := [.primary, .guard .roof, .guard .floor, .guard .cap,
  .guard .plus, .guard .minus]

theorem Arm.mem_all : ∀ i, i ∈ Arm.all := by decide

namespace Aim
variable {b : Blade} (g : Aim b)

def inlet : Pointer := ⟨g.R, g.R • b.axisF, g.R * b.F 0⟩

def tip : Arm → Pointer
  | .primary => ⟨g.R, g.R • b.axisG, g.R * b.G 0⟩
  | .guard i => ⟨g.m, g.m • b.axisGuard i, g.m * b.guard i 0⟩

def stone := g.R * (-b.a)

def near : Pointer := ⟨g.R * (1/2), 0, g.stone⟩
def far : Pointer := ⟨g.R * (3/2), 0, g.stone⟩

def wall (p : Glass) := g.R * b.wall p.1

variable (p : Glass)

lemma read_inlet : g.inlet.read p = g.R * (b.F p.2 - p.1) := by
  rw [← b.F_aff p.2]
  simp only [inlet, Pointer.read, real_inner_smul_left]
  ring

lemma read_primary : (g.tip .primary).read p = g.R * (b.G p.2 - p.1) := by
  rw [← b.G_aff p.2]
  simp only [tip, Pointer.read, real_inner_smul_left]
  ring

lemma read_guard (i : Guard) :
    (g.tip (.guard i)).read p = g.m * (b.guard i p.2 - p.1) := by
  rw [← b.guard_aff i p.2]
  simp only [tip, Pointer.read, real_inner_smul_left]
  ring

lemma wall_read : g.wall p = max (g.near.read p) (g.far.read p) := by
  rw [wall, Blade.wall, mul_max_of_nonneg _ _ g.R_pos.le]
  simp only [near, far, Pointer.read, inner_zero_left, stone]
  congr 1 <;> ring

lemma inlet_fee : g.inlet.fee < g.stone :=
  mul_lt_mul_of_pos_left b.F_lt g.R_pos

lemma stone_neg : g.stone < 0 :=
  mul_neg_of_pos_of_neg g.R_pos (neg_neg_of_pos b.a_pos)

lemma tip_fee (i) : g.stone < (g.tip i).fee := by
  cases i with
  | primary => exact mul_lt_mul_of_pos_left b.G_gt g.R_pos
  | guard i =>
    change _ < g.R * b.θ * _
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (b.guard_gt i) g.R_pos

lemma wall_zero : g.wall 0 = g.stone := by
  simp [wall, Blade.wall, stone]

@[fun_prop] lemma continuous_wall : Continuous g.wall := by
  unfold wall Blade.wall
  fun_prop

def pointers := g.inlet :: g.near :: g.far :: Arm.all.map g.tip

lemma run_span {a} (ha : a ∈ g.pointers) : g.m ≤ a.run ∧ a.run ≤ g.S := by
  have h : g.m ≤ g.R * (1/2) := mul_le_mul_of_nonneg_left b.θ_le g.R_pos.le
  have h0 : g.m ≤ g.R ∧ g.R ≤ g.S := by
    constructor <;> linarith [g.R_pos, g.gap]
  simp only [pointers, List.mem_cons, List.mem_map] at ha
  rcases ha with rfl | rfl | rfl | ⟨i, _, rfl⟩
  · exact h0
  · exact ⟨h, by unfold near; dsimp; linarith [g.R_pos]⟩
  · unfold far; dsimp
    constructor <;> linarith [g.R_pos, g.gap]
  · cases i
    · exact h0
    · exact ⟨le_rfl, g.m_lt.le⟩

end Aim

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar

/-!
## Detector mask assembly
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Aim

open Bose

private lemma single_profile (a : AffineEnd Space) (p) :
    Clause.profile ⟨a,[]⟩ p = aff a p := by
  let s := [a]
  have : Nonempty {x // x ∈ s} := ⟨⟨a, by simp [s]⟩⟩
  change (⨆ x : {x // x ∈ s}, aff x p) = _
  refine Eq.trans ?_ (ciSup_const (ι := {x // x ∈ s}))
  congr 1
  funext x
  rw [List.mem_singleton.mp x.property]

private lemma triple_profile (a b c : AffineEnd Space) (p) :
    Clause.profile ⟨a,[b,c]⟩ p = max (aff a p) (max (aff b p) (aff c p)) := by
  let s := [a,b,c]
  have : Nonempty {x // x ∈ s} := ⟨⟨a, by simp [s]⟩⟩
  have : Finite {x // x ∈ s} := s.finite_toSet
  let f (x : {x // x ∈ s}) := aff x p
  change (⨆ x, f x) = _
  apply le_antisymm
  · apply ciSup_le
    rintro ⟨x,hx⟩
    simp [s] at hx
    rcases hx with rfl|rfl|rfl <;> simp [f]
  · exact max_le (Finite.le_ciSup f ⟨a, by simp [s]⟩)
      (max_le (Finite.le_ciSup f ⟨b, by simp [s]⟩) (Finite.le_ciSup f ⟨c, by simp [s]⟩))

variable {b : Blade} (g : Aim b) (T : ℝ) (t : Tilt)

def start : Clause Space :=
  ⟨(g.inlet.loc T, t.head g.inlet.fee), []⟩

def add (i : Arm) : Clause Space :=
  ⟨((g.tip i).loc T, t.root (i.bonus t) (g.tip i).fee),
    [(g.near.loc T, t.tap (i.bonus t) g.stone), (g.far.loc T, t.tap (i.bonus t) g.stone)]⟩

def stack : List Arm → Mask Space
  | [] => .base (g.start T t)
  | i :: l => .clip (stack l) (g.add T t i)

def detector : Mask Space := g.stack T t Arm.all

lemma start_profile (p) :
    (g.start T t).profile p = t.head (g.inlet.read (lens T p)) := by
  rw [start, single_profile, Pointer.read_eq]
  unfold Tilt.head
  ring

lemma root_aff (i p) :
    aff (g.add T t i).o p = t.root (i.bonus t) ((g.tip i).read (lens T p)) := by
  simp only [add, Pointer.read_eq, Tilt.root]
  ring

lemma add_profile (i p) :
    (g.add T t i).profile p =
      t.clause (i.bonus t) ((g.tip i).read (lens T p)) (g.wall (lens T p)) := by
  rw [add, triple_profile, Tilt.clause, g.wall_read]
  refine congrArg₂ max (g.root_aff T t i p) ?_
  simp only [Tilt.tap, Tilt.root, Pointer.read_eq, ← max_sub_sub_right, ← max_add_add_right]
  have en : g.near.fee = g.stone := rfl
  have ef : g.far.fee = g.stone := rfl
  rw [en,ef]
  congr 1 <;> ring

lemma le_stack (l) (p) (x) :
    x ≤ (g.stack T t l).profile p ↔
      x ≤ (g.start T t).profile p ∧ ∀ i ∈ l, x ≤ (g.add T t i).profile p := by
  induction l with
  | nil => simp [stack, Mask.profile]
  | cons i l ih =>
    rw [stack, Mask.profile, le_min_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [and_assoc, and_comm (a := ∀ i ∈ l, _)]

lemma stack_zero (l) :
    (g.stack T t l).profile 0 ≤ t.head g.inlet.fee := by
  have h := ((g.le_stack T t l 0 _).mp le_rfl).1
  simpa only [start, single_profile, aff_zero] using h

lemma stack_valid {t} (h : Tilt.Safe t) (l) : (g.stack T t l).Valid := by
  induction l with
  | nil => exact True.intro
  | cons i l ih =>
    rw [stack, Mask.Valid]
    refine ⟨ih, (g.stack_zero T t l).trans_lt ?_, ?_⟩
    · simp only [Tilt.head, add, Tilt.root]
      linarith [g.inlet_fee, g.tip_fee i, h.tax_nn, i.bonus_nonneg h]
    · intro e he
      simp only [add,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      all_goals
        simp only [add, Tilt.tap, Tilt.root]
        linarith [g.tip_fee i, h.wear]

lemma detector_valid {t} (h : Tilt.Safe t) : (g.detector T t).Valid :=
  g.stack_valid T h _

lemma detector_zero {t} (h : Tilt.Safe t) (h' : 0 ≤ t.drop) :
    (g.detector T t).profile 0 < 0 := by
  refine (g.stack_zero T t _).trans_lt ?_
  unfold Tilt.head
  linarith [h.tax_nn, g.inlet_fee, g.stone_neg]

def edge (p : Glass) := g.m * (b.rim p.2 - p.1)

lemma shade_eq (p : Glass) :
    g.shade t p = t.cover (g.inlet.read p) ((g.tip .primary).read p)
      (g.edge p) (g.wall p) := by
  rw [g.read_inlet, g.read_primary, edge, m, mul_assoc]
  rfl

lemma detector_profile (p) :
    (g.detector T t).profile p = g.shade t (lens T p) := by
  rw [g.shade_eq, Tilt.cover]
  apply le_antisymm
  · have h := (g.le_stack T t Arm.all p _).mp le_rfl
    rw [start_profile] at h
    have k (i) := h.2 i (Arm.mem_all _)
    simp_rw [add_profile] at k
    refine le_min (le_min h.1 (k .primary)) ?_
    obtain ⟨i, hi⟩ := b.exists_guard_eq (lens T p).2
    specialize k (.guard i)
    rw [read_guard, hi] at k
    exact k
  · rw [detector, le_stack, start_profile]
    refine ⟨min_le_of_left_le (min_le_left ..), fun i _ => ?_⟩
    rw [add_profile]
    cases i with
    | primary => exact min_le_of_left_le (min_le_right ..)
    | guard i =>
      refine min_le_of_right_le ?_
      rw [read_guard, edge, Arm.bonus, Tilt.clause_eq, Tilt.clause_eq]
      have hm := g.m_pos.le
      gcongr
      exact b.rim_le_guard ..

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Aim
