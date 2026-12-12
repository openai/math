module

public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Register.PushPull
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Blocks
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Adjunction

/-!
# Graph opening

Taking a join with a graph opens the window along the scalar slope.
This determines defects and activity exactly.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open Register MovingFlags Growth LimitState Filter
open scoped Alphabet

variable {ι : Type}
variable [StateSpace.Facts] [DigitScale.Facts] {M : DigitScale ι}

local notation "Ω" => UltraGerm M.U ℂ
local notation "Two" => Unit ⊕ Unit
local notation "sl" z => (z • (1 : Matrix Unit Unit Ω))

variable {n : ι → ℕ}
variable {x y a b : Register M.toScaledFamily n Unit} {z w : UltraGerm M.U ℂ}

omit [StateSpace.Facts] [DigitScale.Facts] in
theorem small_sl (hz : M.K.log.Sub z) : M.Small (z • (1 : Matrix Unit Unit Ω)) := by
  rintro ⟨⟩ ⟨⟩
  simpa using hz

theorem band_graph (hx : Band 0 1 x) (hy : Band 0 1 y) (z : Ω) : Band 0 1 (graph x y z) :=
  band_push _ (band_pair.mpr ⟨hx,hy⟩)

theorem graph_mono (hx : x ≤ a) (hy : y ≤ b) (z : Ω) : graph x y z ≤ graph a b z :=
  push_mono _ (pair_mono hx hy)

theorem graph_conj (x y : Register M.toScaledFamily n Unit) (z : Ω) :
    conj (graph x y z) = graph (conj x) (conj y) (germConj M.U z) := by
  rw [graph, graph, conj_push, map_rise, conj_pair]

theorem arrow_rise :
    Arrow (rise z) (pair x y) (pair a b) ↔ x ≤ a ∧ Arrow (sl z) y a ∧ y ≤ b := by
  rw [arrow_from_pair, arrow_to_pair_aux (M.quasi_q ..), arrow_to_pair_aux (M.quasi_q ..),
    rise_fromBlocks]
  change (Arrow 1 x a ∧ Arrow 0 x b) ∧ Arrow (sl z) y a ∧ Arrow 1 y b ↔ _
  simp

theorem graph_le (hx : x ≤ a) (hy : y ≤ b) (ha : Band 0 1 a) (hb : Band 0 1 b)
    (hz : Arrow (sl z) y a) :
    graph x y z ≤ pair a b :=
  (arrow_rise.mpr ⟨hx,hz,hy⟩).push_le (band_pair.mpr ⟨ha,hb⟩).lower

private theorem lower (hx : Band 0 1 x) (hy : Band 0 1 y)
    (k : Register M.toScaledFamily n Two) (hp : pair x y ≤ k) (hg : graph a y z ≤ k)
    (hz : M.K.log.Sub z) :
    pair (x ⊔ a ⊔ push (sl z) y) y ≤ k := by
  have hk := (band_pair.mpr ⟨hx,hy⟩).lower.trans hp
  obtain ⟨hx', hy'⟩ := arrow_from_pair.mp (arrow_one.mpr hp)
  obtain ⟨ha', hf'⟩ := arrow_from_pair.mp ((push_le hk).mp hg)
  let l := (1 : Matrix Two Two Ω).submatrix id Sum.inl
  have hl : M.Small l := by
    rintro (_|_) ⟨⟩
    · exact M.K.log.sub_one
    · exact M.K.log.good_zero
  have same : (rise z).submatrix id Sum.inl = l := by
    ext (_|_) _ <;> rfl
  have same' : l * (sl z) = (rise z).submatrix id Sum.inr -
      (1 : Matrix Two Two Ω).submatrix id Sum.inr := by
    ext (i|i) j <;> cases i <;> cases j <;> simp [l, Matrix.mul_apply, rise, Matrix.one_apply]
  rw [same] at ha'
  rw [← arrow_one, arrow_from_pair]
  refine ⟨?_,hy'⟩
  have hw : Arrow l (push (sl z) y) k :=
    (arrow_from_push (small_sl hz) hl hk).mpr (by rw [same']; exact hf'.sub hy')
  simpa only [sup_idem] using (hx'.sup ha').sup hw

/-- The opening formula: joining an edge product with a graph. -/
theorem opening (hx : Band 0 1 x) (ha : Band 0 1 a) (hy : Band 0 1 y)
    (hz : M.K.log.Sub z) :
    pair x y ⊔ graph a y z = pair (x ⊔ a ⊔ push (sl z) y) y :=
  le_antisymm
    (sup_le (pair_mono (le_sup_left.trans le_sup_left) le_rfl)
      (graph_le (le_sup_right.trans le_sup_left) le_rfl
        ((hx.sup ha).sup (band_push _ hy)) hy
        ((arrow_push _ y).weaken le_rfl le_sup_right)))
    (lower hx hy _ le_sup_left le_sup_right hz)

/-- Activity as a D-test within the edge packet. -/
theorem D_graph_pair (hx : Band 0 1 x) (hy : Band 0 1 y)
    (hz : M.K.log.Sub z) :
    D (graph x y z) (pair x y) = active x y z := by
  rw [D_via_sup, sup_comm, opening hx hx hy hz, sup_idem,
    length_pair, length_pair, active, D_via_sup, sup_comm]
  ring

theorem active_swap (hx : Band 0 1 x) (hy : Band 0 1 y)
    (mx : Maxwell M x) (my : Maxwell M y) (hz : M.K.log.Sub z) :
    active (x ⊓ y) y z = active x (x ⊔ y) z := by
  have ax := (mx z hz).push_le hx.lower
  have ay := (my z hz).push_le hy.lower
  rw [active, active, D_inf_right_of_le ay]
  have e : push (sl z) (x ⊔ y) = push (sl z) x ⊔ push (sl z) y :=
    back_sup (M.quasi_q ..) _ _ _
  rw [e, sup_comm, D_sup_left_of_le ax]

theorem active_conj :
    active (conj x) (conj y) (germConj M.U z) = active x y z := by
  rw [active, active]
  conv => rhs; rw [← D_conj, conj_push]
  have e : (sl z).map (germConj M.U) = (sl (germConj M.U z)) := by
    ext i j
    cases i; cases j
    simp
  rw [e]

theorem graph_zero (hx : Band 0 1 x) (hy : Band 0 1 y) : graph x y 0 = pair x y := by
  rw [graph, rise_zero]
  exact push_one (band_pair.mpr ⟨hx,hy⟩).lower

omit [DigitScale.Facts] in
theorem diamond_of_crossing {x y a : FullRegister M Unit}
    (hx : x ≤ a) (hy : y ≤ a) (rx : Resolved x a)
    {c : ℝ}
    (cross : ∀ ε > (0:ℝ), D a y ≤
      D (lowBits (cut M c) x) (lowBits (cut M c) y) + algebraMap ℝ _ ε) :
    x ⊔ y = a ∧ Resolved (x ⊓ y) a := by
  let X := lowBits (cut M c) x
  let Y := lowBits (cut M c) y
  have hc : D a y ≤ D X Y := by
    rw [← a.represents.D_eq y.represents, ← X.represents.D_eq Y.represents]
    apply trim_gap
    intro ε he
    exact (a.represents.D_eq y.represents).trans_le ((cross ε he).trans
      (add_le_add (X.represents.D_eq Y.represents).ge le_rfl))
  have hl : D X Y ≤ D x y := D_lowBits (cut_le M _) x y
  constructor
  · apply eq_of_length_le (sup_le hx hy)
    have h := hc.trans hl
    rw [D_of_le hy, D_via_sup] at h
    exact (sub_le_sub_iff_right _).mp h
  · refine Resolved.trans ?_ rx inf_le_left hx
    refine ⟨c, ?_⟩
    rw [lowBits_inf (cut_le M _), inf_comm, inf_comm x y,
      D_inf_right_of_le le_rfl, D_inf_right_of_le le_rfl]
    exact le_antisymm hl ((D_mono_left hx y).trans hc)

end OAI.NumberTheory.Transcendence.Schanuel.Signs
