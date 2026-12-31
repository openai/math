module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Mesh

/-!
# Half-open intervals
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Seg

variable {I J K I' J' : Seg} {s t x y : ℝ}

theorem mem : x ∈ I ↔ I.lo ≤ x ∧ x < I.hi := Iff.rfl
@[simp] theorem mem_set : x ∈ I.set ↔ x ∈ I := Iff.rfl
theorem le : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Iff.rfl

theorem mem_mono (h : I ≤ J) (hx : x ∈ I) : x ∈ J :=
  ⟨h.1.trans hx.1, hx.2.trans_le h.2⟩

theorem set_mono (h : I ≤ J) : I.set ⊆ J.set := fun _ hx => mem_mono h hx

@[simp] theorem lo_mem : I.lo ∈ I ↔ I.Pos := and_iff_right le_rfl

theorem Pos.lo_mem (h : I.Pos) : I.lo ∈ I := Seg.lo_mem.mpr h

@[simp] theorem hi_not_mem (I : Seg) : I.hi ∉ I := fun h => lt_irrefl _ h.2

theorem pos_of_mem (hx : x ∈ I) : I.Pos := hx.1.trans_lt hx.2

theorem Pos.lt (h : I.Pos) : I.lo < I.hi := h

theorem Pos.mono (h : I.Pos) (hIJ : I ≤ J) : J.Pos :=
  pos_of_mem (mem_mono hIJ h.lo_mem)

theorem Pos.le_iff (h : I.Pos) : I ≤ J ↔ I.set ⊆ J.set := by
  refine ⟨set_mono, fun g => ?_⟩
  have h₀ : I.lo ∈ J := g h.lo_mem
  refine ⟨h₀.1, le_of_not_gt fun h₁ => ?_⟩
  exact J.hi_not_mem (g ⟨h₀.2.le, h₁⟩)

theorem Hit.symm (h : I.Hit J) : J.Hit I :=
  let ⟨x, hx, hy⟩ := h; ⟨x, hy, hx⟩

theorem Hit.pos (h : I.Hit J) : I.Pos :=
  let ⟨_, hx, _⟩ := h; pos_of_mem hx

theorem Hit.lt (h : I.Hit J) : I.lo < J.hi :=
  let ⟨_, hx, hy⟩ := h; hx.1.trans_lt hy.2

theorem Hit.mono (h : I.Hit J) (hi : I ≤ I') (hj : J ≤ J') : I'.Hit J' :=
  let ⟨x, hx, hy⟩ := h; ⟨x, mem_mono hi hx, mem_mono hj hy⟩

theorem Pos.hit (h : I.Pos) : I.Hit I := ⟨_, h.lo_mem, h.lo_mem⟩

theorem Pos.hit_iff (hi : I.Pos) (hj : J.Pos) :
    I.Hit J ↔ I.lo < J.hi ∧ J.lo < I.hi :=
  ⟨fun h => ⟨h.lt, h.symm.lt⟩, fun h =>
    ⟨max I.lo J.lo, ⟨le_max_left .., max_lt hi h.2⟩, le_max_right .., max_lt h.1 hj⟩⟩

theorem not_hit_of_le (h : I.hi ≤ J.lo) : ¬ I.Hit J :=
  fun hh => hh.symm.lt.not_ge h

theorem Pos.not_hit_iff (hi : I.Pos) (hj : J.Pos) :
    ¬ I.Hit J ↔ I.hi ≤ J.lo ∨ J.hi ≤ I.lo := by
  rw [hi.hit_iff hj, not_and_or, not_lt, not_lt, or_comm]

/-! ### Span, cost and representative -/

open Real

theorem span_pos : 0 < I.span ↔ I.Pos := sub_pos

theorem Pos.span_pos (hi : I.Pos) : 0 < I.span := sub_pos.mpr hi

theorem cost_pos : 0 < I.cost ↔ I.Pos := sub_pos.trans exp_lt_exp

theorem Pos.cost_pos (hi : I.Pos) : 0 < I.cost := Seg.cost_pos.mpr hi

theorem span_mono (h : I ≤ J) : I.span ≤ J.span := sub_le_sub h.2 h.1

theorem cost_mono (h : I ≤ J) : I.cost ≤ J.cost :=
  sub_le_sub (exp_le_exp.mpr h.2) (exp_le_exp.mpr h.1)

theorem sub_lt_span (hx : x ∈ I) (hy : y ∈ I) : x - y < I.span :=
  add_lt_add_of_lt_of_le hx.2 (neg_le_neg hy.1)

theorem abs_sub_lt_span (hx : x ∈ I) (hy : y ∈ I) : |x - y| < I.span := by
  rw [abs_sub_lt_iff]
  exact ⟨sub_lt_span hx hy, sub_lt_span hy hx⟩

theorem cost_lo (I : Seg) : I.cost = exp I.lo * (exp I.span - 1) := by
  rw [mul_sub, mul_one, ← exp_add, span, add_sub_cancel]
  rfl

theorem cost_hi (I : Seg) : I.cost = exp I.hi * (1 - exp (-I.span)) := by
  rw [mul_sub, mul_one, ← exp_add, span, neg_sub, add_sub_cancel]
  rfl

theorem cost_lt_exp_hi (I : Seg) : I.cost < exp I.hi := sub_lt_self _ (exp_pos _)

theorem Pos.cost_lower (hi : I.Pos) : exp I.lo * I.span < I.cost := by
  rw [I.cost_lo]
  exact mul_lt_mul_of_pos_left (lt_sub_iff_add_lt.mpr (add_one_lt_exp hi.span_pos.ne'))
    (exp_pos _)

theorem Pos.cost_upper (hi : I.Pos) : I.cost < exp I.hi * I.span := by
  rw [I.cost_hi]
  refine mul_lt_mul_of_pos_left ?_ (exp_pos _)
  linarith only [add_one_lt_exp (neg_ne_zero.mpr hi.span_pos.ne')]

theorem Pos.exp_rep (hi : I.Pos) : exp I.rep = I.cost / I.span :=
  exp_log (div_pos hi.cost_pos hi.span_pos)

theorem Pos.rep_mul (hi : I.Pos) : exp I.rep * I.span = I.cost := by
  rw [hi.exp_rep, div_mul_cancel₀ _ hi.span_pos.ne']

theorem Pos.lt_rep (hi : I.Pos) : I.lo < I.rep := by
  rw [← exp_lt_exp, hi.exp_rep, lt_div_iff₀ hi.span_pos]
  exact hi.cost_lower

theorem Pos.rep_lt (hi : I.Pos) : I.rep < I.hi := by
  rw [← exp_lt_exp, hi.exp_rep, div_lt_iff₀ hi.span_pos]
  exact hi.cost_upper

theorem Pos.rep_mem (hi : I.Pos) : I.rep ∈ I := ⟨hi.lt_rep.le, hi.rep_lt⟩

/-! ### Endpoints and cuts -/

@[simp] theorem mem_endpoints : x ∈ I.endpoints ↔ x = I.lo ∨ x = I.hi := by
  simp [endpoints]

theorem lo_endpoint (I : Seg) : I.lo ∈ I.endpoints := mem_endpoints.mpr (Or.inl rfl)

theorem hi_endpoint (I : Seg) : I.hi ∈ I.endpoints := mem_endpoints.mpr (Or.inr rfl)

theorem card_endpoints (I : Seg) : I.endpoints.card ≤ 2 := by
  simpa [endpoints] using Finset.card_insert_le I.lo {I.hi}

theorem Clear.mono (h : I.Clear x) (hj : J ≤ I) : J.Clear x :=
  Or.imp (·.trans hj.1) (hj.2.trans ·) h

theorem clear_endpoint (hx : x ∈ I.endpoints) : I.Clear x := by
  rcases mem_endpoints.mp hx with rfl | rfl
  · exact Or.inl le_rfl
  · exact Or.inr le_rfl

theorem Hit.le_of_clear (h : I.Hit J) (hc : ∀ s ∈ J.endpoints, I.Clear s) : I ≤ J :=
  ⟨(hc _ J.lo_endpoint).resolve_right h.symm.lt.not_ge,
    (hc _ J.hi_endpoint).resolve_left h.lt.not_ge⟩

theorem Pos.clear_of_not_hit (hi : I.Pos) (hj : J.Pos) (h : ¬ I.Hit J)
    (hx : x ∈ J.endpoints) : I.Clear x := by
  rcases (hi.not_hit_iff hj).mp h with g | g
  · right
    rcases mem_endpoints.mp hx with rfl | rfl
    · exact g
    · exact g.trans hj.lt.le
  · left
    rcases mem_endpoints.mp hx with rfl | rfl
    · exact hj.lt.le.trans g
    · exact g

/-! ### Shifts -/

@[simp] theorem lo_shift (I : Seg) (t : ℝ) : (I.shift t).lo = I.lo + t := rfl
@[simp] theorem hi_shift (I : Seg) (t : ℝ) : (I.shift t).hi = I.hi + t := rfl

@[simp] theorem shift_zero (I : Seg) : I.shift 0 = I := by ext <;> simp

theorem shift_shift (I : Seg) (s t : ℝ) : (I.shift s).shift t = I.shift (s + t) := by
  ext <;> simp [add_assoc]

@[simp] theorem shift_neg_cancel (I : Seg) (t : ℝ) : (I.shift (-t)).shift t = I := by
  simp [shift_shift]

@[simp] theorem shift_cancel_neg (I : Seg) (t : ℝ) : (I.shift t).shift (-t) = I := by
  simp [shift_shift]

@[simp] theorem span_shift (I : Seg) (t : ℝ) : (I.shift t).span = I.span := by
  simp [span]

theorem cost_shift (I : Seg) (t : ℝ) : (I.shift t).cost = I.cost * exp t := by
  simp [cost, exp_add, sub_mul]

@[simp] theorem shift_pos : (I.shift t).Pos ↔ I.Pos := by simp [Pos]

theorem Pos.shift (hi : I.Pos) (t : ℝ) : (I.shift t).Pos := shift_pos.mpr hi

theorem Pos.rep_shift (hi : I.Pos) (t : ℝ) : (I.shift t).rep = I.rep + t := by
  apply exp_injective
  rw [(hi.shift _).exp_rep, cost_shift, span_shift, exp_add, hi.exp_rep, mul_div_right_comm]

theorem mem_shift : x ∈ I.shift t ↔ x - t ∈ I := by
  simp [mem, le_sub_iff_add_le, sub_lt_iff_lt_add]

@[simp] theorem add_mem_shift : x + t ∈ I.shift t ↔ x ∈ I := by simp [mem_shift]

theorem endpoint_shift : x ∈ (I.shift t).endpoints ↔ x - t ∈ I.endpoints := by
  simp [sub_eq_iff_eq_add]

theorem clear_shift : (I.shift t).Clear x ↔ I.Clear (x - t) := by
  simp [Clear, le_sub_iff_add_le]

@[simp] theorem shift_le_shift : I.shift t ≤ J.shift t ↔ I ≤ J := by
  simp [le]

theorem shift_le : I.shift t ≤ J ↔ I ≤ J.shift (-t) := by
  rw [← @shift_le_shift I _ t, shift_neg_cancel]

@[simp] theorem shift_hit_shift : (I.shift t).Hit (J.shift t) ↔ I.Hit J := by
  constructor
  · rintro ⟨_, hx, hy⟩
    exact ⟨_, mem_shift.mp hx, mem_shift.mp hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x + t, add_mem_shift.mpr hx, add_mem_shift.mpr hy⟩

theorem shift_hit : (I.shift t).Hit J ↔ I.Hit (J.shift (-t)) := by
  rw [← @shift_hit_shift I _ t, shift_neg_cancel]

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Seg
