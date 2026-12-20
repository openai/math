module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Line

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

scoped notation "o₀" => ((0 : ℚ) : P)
scoped notation "o₁" => ((1 : ℚ) : P)
scoped notation "o₋" => ((-1 : ℚ) : P)

/-- Permutes ∞→0→1→∞. -/
def twist : SG := ⟨!![0, -1; 1, -1], by simp⟩

@[simp] theorem twist_one : sgQ twist • o₁ = ∞ := by
  rw [QG.smul_coe, sgQ_m, sg_c, sg_d, ratio_eq_infty]
  norm_num [twist]

@[simp] theorem twist_infty : sgQ twist • (∞ : P) = o₀ := by
  rw [QG.smul_infty, sgQ_m, sg_a, sg_c]
  norm_num [twist]

@[simp] theorem twist_zero : sgQ twist • o₀ = o₁ := by
  rw [QG.smul_zero, sgQ_m, sg_b, sg_d]
  norm_num [twist, ratio]

/-- Strictly positively oriented triple; i.e. `b` inside the arc from `a` to `c`. -/
def Arc (a b c : P) : Prop :=
  ∃ g : QG, g • (∞ : P) = a ∧ g • o₀ = b ∧ g • o₁ = c

variable {a b c d x y z : P}

theorem Arc.rot (h : Arc a b c) : Arc b c a := by
  obtain ⟨g, rfl, rfl, rfl⟩ := h
  exact ⟨g * sgQ twist, by simp [mul_smul]⟩

theorem arc_rot : Arc a b c ↔ Arc b c a := ⟨Arc.rot, fun h => h.rot.rot⟩

theorem Arc.ne (h : Arc a b c) : a ≠ b := by
  obtain ⟨g, rfl, rfl, rfl⟩ := h
  intro e
  have := smul_left_cancel g e
  simp at this

@[simp] theorem not_arc_left : ¬Arc a a b := fun h => h.ne rfl
@[simp] theorem not_arc_right : ¬Arc a b b := fun h => h.rot.ne rfl
@[simp] theorem not_arc_outer : ¬Arc a b a := fun h => h.rot.rot.ne rfl

theorem Arc.map (h : Arc a b c) (g : QG) : Arc (g • a) (g • b) (g • c) := by
  obtain ⟨f, rfl, rfl, rfl⟩ := h
  exact ⟨g * f, by simp [mul_smul]⟩

@[simp] theorem arc_map (g : QG) : Arc (g • a) (g • b) (g • c) ↔ Arc a b c :=
  ⟨fun h => by simpa using h.map g⁻¹, fun h => h.map g⟩

@[simp] theorem arc_infty {u v : ℚ} : Arc ∞ u v ↔ u < v := by
  constructor
  · rintro ⟨g, hc, hu, hv⟩
    rw [QG.smul_infty_eq] at hc
    have h : 0 < g.m.a * g.m.d := by
      simpa [GL2.val_det, hc] using g.pos
    have hd : g.m.d ≠ 0 := right_ne_zero_of_mul h.ne'
    have h' : 0 < g.m.a / g.m.d := div_pos_iff.mpr (mul_pos_iff.mp h)
    rw [QG.smul_zero, ratio_ne_zero _ hd, OnePoint.coe_eq_coe] at hu
    rw [QG.smul_coe, mul_one, mul_one, hc, zero_add, ratio_ne_zero _ hd, OnePoint.coe_eq_coe] at hv
    rw [← hu, ← hv, add_div]
    exact lt_add_of_pos_left _ h'
  · intro h
    exact ⟨QG.of (v-u) u 0 1 (by simpa), by simp, by simp [QG.smul_zero],
      by simp [QG.smul_coe]⟩

theorem exists_anchor (a : P) : ∃ g : QG, g • a = ∞ := by
  obtain ⟨γ, rfl⟩ := exists_sgQ_infty a
  exact ⟨_, inv_smul_smul _ _⟩

theorem Arc.trans (h : Arc a b c) (i : Arc a c d) : Arc a b d := by
  obtain ⟨g, e⟩ := exists_anchor a
  rw [← arc_map g, e] at h i ⊢
  revert i
  revert h
  cases g • b using OnePoint.rec <;> cases g • c using OnePoint.rec <;>
    cases g • d using OnePoint.rec <;> simp
  exact fun h i => h.trans i

theorem Arc.asymm (h : Arc a b c) (i : Arc c b a) : False :=
  not_arc_right (h.trans i.rot.rot)

theorem arc_total (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Arc a b c ∨ Arc c b a := by
  rw [← arc_rot (a := a) (b := c)]
  obtain ⟨g, e⟩ := exists_anchor a
  rw [← arc_map g (b := b), ← arc_map g (b := c)]
  replace hab : g • a ≠ g • b := fun h => hab (smul_left_cancel _ h)
  replace hbc : g • b ≠ g • c := fun h => hbc (smul_left_cancel _ h)
  replace hac : g • a ≠ g • c := fun h => hac (smul_left_cancel _ h)
  rw [e] at hab hac ⊢
  revert hab hac hbc
  cases g • b using OnePoint.rec <;> cases g • c using OnePoint.rec <;> simp

open scoped Classical in
/-- Iverson bracket. -/
def tick (p : Prop) : ℤ := if p then 1 else 0

theorem tick_of {p : Prop} (h : p) : tick p = 1 := ite_eq_left h

theorem tick_not {p : Prop} (h : ¬p) : tick p = 0 := ite_eq_right h

@[simp] theorem tick_true : tick True = 1 := tick_of trivial

@[simp] theorem tick_false : tick False = 0 := tick_not not_false

@[simp] theorem tick_ne_zero (p : Prop) : tick p ≠ 0 ↔ p := by
  by_cases h : p <;> simp [h]

theorem tick_and (p q : Prop) : tick (p ∧ q) = tick p * tick q := by
  by_cases h : p <;> simp [h]

theorem tick_reverse (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    tick (Arc a b c) = 1 - tick (Arc c b a) := by
  rcases arc_total hab hbc hac with h|h <;> simp [h, tick_not h.asymm]

/-- Signed count of strict crossings, +1 on cyclic order x,a,y,b. -/
def link (x y a b : P) : ℤ :=
  tick (Arc b x a) * tick (Arc a y b) -
  tick (Arc b y a) * tick (Arc a x b)

@[simp] theorem link_map (g : QG) (x y a b : P) :
    link (g • x) (g • y) (g • a) (g • b) = link x y a b := by simp [link]

@[simp] theorem link_left_self : link x x a b = 0 := sub_self _

@[simp] theorem link_right_self : link x y a a = 0 := by simp [link]

theorem link_left_swap (x y a b : P) : link y x a b = -link x y a b :=
  (neg_sub _ _).symm

theorem link_right_swap (x y a b : P) : link x y b a = -link x y a b := by
  unfold link
  rw [neg_sub]
  congr 1 <;> exact mul_comm _ _

private theorem four_forward :
    Arc b x a ∧ Arc a y b → Arc x a y ∧ Arc y b x := by
  rintro ⟨h, i⟩
  exact ⟨(i.trans h.rot.rot).rot.rot, (h.trans i.rot.rot).rot.rot⟩

private theorem four : Arc b x a ∧ Arc a y b ↔ Arc x a y ∧ Arc y b x :=
  ⟨four_forward, fun h => (four_forward h).symm⟩

theorem link_swap (x y a b : P) : link x y a b = -link a b x y := by
  unfold link
  simp only [← tick_and, neg_sub]
  rw [four (x := x), four (x := y) (b := b)]
  rw [and_comm]

theorem link_one (h : Arc b x a) (k : Arc a y b) : link x y a b = 1 := by
  simp [link, h, k, tick_not h.asymm]

theorem link_ne_zero :
    link x y a b ≠ 0 ↔
    Arc b x a ∧ Arc a y b ∨ Arc b y a ∧ Arc a x b := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra k
    obtain ⟨i,j⟩ := not_or.mp k
    exact h (by simp [link, ← tick_and, i, j])
  · rintro (⟨i,j⟩|⟨i,j⟩)
    · rw [link_one i j]; decide
    · rw [link_left_swap, link_one i j]; decide

/-- Potential kernel, on the complement of the boundary. -/
theorem link_disjoint
    (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) :
    link x y a b = tick (Arc a y b) - tick (Arc a x b) := by
  rcases eq_or_ne b a with rfl|e
  · simp
  rw [link, tick_reverse xb.symm xa e, tick_reverse yb.symm ya e]
  ring

theorem link_chain
    (xa : x ≠ a) (xb : x ≠ b)
    (ya : y ≠ a) (yb : y ≠ b)
    (za : z ≠ a) (zb : z ≠ b) :
    link x y a b + link y z a b = link x z a b := by
  rw [link_disjoint xa xb ya yb, link_disjoint ya yb za zb, link_disjoint xa xb za zb]
  abel

theorem link_chain_right
    (ax : a ≠ x) (ay : a ≠ y)
    (bx : b ≠ x) (by' : b ≠ y)
    (cx : c ≠ x) (cy : c ≠ y) :
    link x y a b + link x y b c = link x y a c := by
  rw [link_swap x y a b, link_swap x y b c, link_swap x y a c,
    ← neg_add, link_chain ax ay bx by' cx cy]

end OAI.NumberTheory.RankCircuits.XL.Cross
