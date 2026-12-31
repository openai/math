module

public import OAI.NumberTheory.Langlands.Tensor.TensorChange
public import OAI.NumberTheory.Langlands.Tensor.Move

/-! # Change of fields, sites and scales -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {K L : Type} [Field K] [Field L]

namespace Tariff

/-- Compatible tariffs (for a field extension). -/
structure Compatible (τ : Tariff K) (ν : Tariff L) (f : K →+* L) : Prop where
  side : ν.side = τ.side
  charge : ∀ x, ν.charge (f x) = τ.charge x

variable {τ : Tariff K} {ν : Tariff L} {f : K →+* L}

theorem Compatible.refl : τ.Compatible τ (RingHom.id K) :=
  ⟨rfl,fun _ => rfl⟩

theorem Compatible.trans {R : Type} [Field R] {σ : Tariff R} {g : L →+* R}
    (h : τ.Compatible ν f) (k : ν.Compatible σ g) :
    τ.Compatible σ (g.comp f) :=
  ⟨k.side.trans h.side,fun _ => (k.charge _).trans (h.charge _)⟩

theorem compatible_of_abs (hs : ν.side = τ.side) (hc : ν.scale = τ.scale)
    (ha : ∀ x, ν.abs (f x) = τ.abs x) : τ.Compatible ν f :=
  ⟨hs,fun x => by simp only [charge,hc,ha]⟩

theorem compatible_trivial (f : K →+* L) :
    trivial.Compatible trivial f := by
  refine ⟨rfl, fun x => ?_⟩
  by_cases h : x = 0
  · simp [h]
  rw [charge_trivial h, charge_trivial ((map_ne_zero_iff _ f.injective).mpr h)]

variable {α β : Type}

theorem Compatible.vec [Finite α] (h : τ.Compatible ν f) (t : α → K) :
    ν.vec (f ∘ t) = τ.vec t := by
  simp only [Tariff.vec_eq, Function.comp_apply, h.side, h.charge]

theorem Compatible.op [Finite α] [Finite β] (h : τ.Compatible ν f) (M : Matrix β α K) :
    ν.op (M.map f) = τ.op M := by
  cases ν with
  | finite v hv c hc =>
    have ht := h.side.symm
    rw [op_nonarch (.finite v hv c hc) rfl, op_nonarch τ ht]
    exact h.vec (fun i : β × α => M i.1 i.2)
  | infinite σ c hc =>
    let ν' := infinite (σ.comp f) c hc
    have k : τ.Compatible ν' (RingHom.id _) := ⟨h.side,h.charge⟩
    change ν'.op M = τ.op M
    have e (t : α → K) : ν'.vec t = τ.vec t := k.vec t
    have e' (t : β → K) : ν'.vec t = τ.vec t := k.vec t
    exact le_antisymm
      (ν'.op_le_iff.mpr (fun t => by rw [e',e]; exact τ.vec_action _ _))
      (τ.op_le_iff.mpr (fun t => by rw [← e', ← e]; exact ν'.vec_action _ _))

section Times

variable (τ) (r : ℝ) (hr : 0 < r)

theorem times_scale : (τ.times r hr).scale = r * τ.scale := by cases τ <;> rfl

theorem times_side : (τ.times r hr).side = r * τ.side := by
  cases τ <;> simp [times, side,mul_div_assoc]

theorem times_abs : (τ.times r hr).abs = τ.abs := by cases τ <;> rfl

theorem times_charge (x) : (τ.times r hr).charge x = ↑r * τ.charge x := by
  rw [charge, charge, times_scale, times_abs, WithBot.coe_mul, mul_assoc]

theorem times_vec (t : α → K) : (τ.times r hr).vec t = ↑r * τ.vec t := by
  rw [vec,vec,times_scale,WithBot.coe_mul,mul_assoc]
  cases τ <;> rfl

theorem times_op (M : Matrix β α K) : (τ.times r hr).op M = ↑r * τ.op M := by
  rw [op,op,times_scale,WithBot.coe_mul,mul_assoc]
  cases τ <;> rfl

theorem trivial_compatible_times :
    (trivial : Tariff K).Compatible (trivial.times r hr) (RingHom.id K) := by
  refine ⟨by simp [times_side], fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [RingHom.id_apply, times_charge, charge_trivial h, mul_zero]

end Times
end Tariff

variable {X Y α β : Type}

theorem map_act (f : K →+* L) [Finite α] {γ} (M : Matrix β α K)
    (t : α × γ → K) :
    f ∘ act M t = act (M.map f) (f ∘ t) := by
  let := Fintype.ofFinite α
  funext i
  simp [act, finsum_eq_sum_of_fintype]

namespace Price

section Over

variable {p : Price X L} {τ : Tariff K} {ν : Tariff L} {f : K →+* L}

theorem over_id (p : Price X L) : p.over (RingHom.id L) = p :=
  Price.ext fun _ _ => over_eval ..

theorem over_over {R : Type} [Field R] (p : Price X L) (f : K →+* L) (g : R →+* K) :
    (p.over f).over g = p.over (f.comp g) :=
  Price.ext fun _ _ => by rw [over_eval, over_eval, over_eval]; rfl

theorem over_width (p : Price X L) (h : τ.Compatible ν f) (s) :
    (p.over f).width τ s = p.width ν s := by
  simp [width, Function.comp_def, h.side]

theorem over_gap (p : Price X L) (h : τ.Compatible ν f) (x y) :
    (p.over f).gap τ x y = p.gap ν x y := over_width p h _

theorem CostLE.over [Finite α] [Finite β] {A : Format X α} {B : Format X β}
    {M : Matrix β α K} {c} (h : p.CostLE A B (M.map f) c) :
    (p.over f).CostLE A B M c := by
  intro _ _ C t
  rw [over_eval, over_eval, map_act]
  exact h C _

theorem MatrixLaw.over (hp : p.MatrixLaw ν) (h : τ.Compatible ν f) :
    (p.over f).MatrixLaw τ := by
  constructor
  intro _ _ _ _ x M
  rw [← h.op]
  exact (hp.matrix x _).over

theorem WeakLaw.over (hp : p.WeakLaw ν) (h : τ.Compatible ν f) :
    (p.over f).WeakLaw τ where
  toMatrixLaw := hp.toMatrixLaw.over h
  bot_iff := by
    intros
    rw [over_eval, hp.bot_iff]
    simp [funext_iff]
  prod := by
    intros
    rw [over_eval, over_eval, over_eval, ← hp.prod]
    simp [Function.comp_def]
  scalar x := by
    rw [over_eval, ← h.charge]
    exact hp.scalar _
  single x t := by rw [over_eval, hp.single, h.vec]
  direct s hs A hA t := by
    simp only [over_eval, over_width _ h, ← h.side]
    exact hp.direct s hs A hA (fun i => f ∘ t i)
  sum_le := by
    intro ι α _ _ s hs A hA t
    let := Fintype.ofFinite ι
    simp only [over_eval, over_width _ h, ← h.side]
    simpa [Function.comp_def, finsum_eq_sum_of_fintype] using
      hp.sum_le s hs hA (fun i => f ∘ t i)

theorem Law.over (hp : p.Law ν) (h : τ.Compatible ν f) :
    (p.over f).Law τ where
  toWeakLaw := hp.toWeakLaw.over h
  width_nonneg _ := by rw [over_width _ h]; exact hp.width_nonneg _
  move x y B t := by rw [over_eval, over_eval, over_gap _ h]; exact hp.move x y B _

end Over

section Along

variable {p : Price X K} {τ : Tariff K}

theorem along_id (p : Price X K) : p.along id = p :=
  Price.ext fun _ _ => by rw [along_eval, Format.map_id]

theorem along_along {Z} (p : Price X K) (f : Y → X) (g : Z → Y) :
    (p.along f).along g = p.along (f ∘ g) :=
  Price.ext fun _ _ => by rw [along_eval, along_eval, along_eval, Format.map_map]

theorem along_width [DecidableEq X] (p : Price X K) (τ) (f : Y → X) (s) :
    (p.along f).width τ s = p.width τ (s.image f) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  rw [width, width, dite_eq_left hs, dite_eq_left (hs.image f), along_eval, Format.map_diag]

theorem along_gap (p : Price X K) (τ) (f : Y → X) (x y) :
    (p.along f).gap τ x y = p.gap τ (f x) (f y) := by
  classical
  simp [gap_def,along_width]

theorem CostLE.along [Finite α] [Finite β] {A : Format Y α} {B : Format Y β}
    {M : Matrix β α K} {c} {f} (h : p.CostLE (A.map f) (B.map f) M c) :
    (p.along f).CostLE A B M c := by
  intro _ _ C t
  rw [along_eval, along_eval, Format.map_prod, Format.map_prod]
  exact h (C.map f) _

theorem MatrixLaw.along (hp : p.MatrixLaw τ) (f : Y → X) :
    (p.along f).MatrixLaw τ := by
  constructor
  intros
  apply CostLE.along
  rw [Format.map_single, Format.map_single]
  exact hp.matrix _ _

theorem WeakLaw.along (hp : p.WeakLaw τ) (f : Y → X) :
    (p.along f).WeakLaw τ where
  toMatrixLaw := hp.toMatrixLaw.along _
  bot_iff := by intros; rw [along_eval,hp.bot_iff]
  prod := by intros; rw [along_eval, along_eval, along_eval, Format.map_prod,hp.prod]
  scalar x := by
    rw [along_eval, show (Format.triv (α := Unit)).map f = .triv from Subsingleton.elim ..,
      hp.scalar]
  single x t := by rw [along_eval, Format.map_single,hp.single]
  direct s hs A hA t := by
    classical
    simp only [along_eval, along_width, Format.map_direct, hp.direct]
  sum_le s hs _ hA t := by
    classical
    simp only [along_eval,along_width]
    refine (hp.sum_le _ (hs.image f) (hA.map f) t).trans (soft_parameter ?_ _)
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr Finset.card_image_le) _) τ.side_nonneg) _

theorem Law.along (hp : p.Law τ) (f : Y → X) :
    (p.along f).Law τ where
  toWeakLaw := hp.toWeakLaw.along _
  width_nonneg s := by
    classical
    rw [along_width]; exact hp.width_nonneg _
  move x y B t := by
    simp only [along_eval,along_gap,Format.map_prod,Format.map_single]
    exact hp.move (f x) (f y) _ t

end Along

section Scale

variable {p : Price X K} {τ : Tariff K} {r : ℝ}

theorem scale_one (p : Price X K) : p.scale 1 = p :=
  Price.ext fun _ _ => by simp

theorem scale_scale (p : Price X K) (r s) : (p.scale r).scale s = p.scale (s*r) :=
  Price.ext fun _ _ => by simp [mul_assoc]

theorem scale_along (p : Price X K) (r) (f : Y → X) :
    (p.scale r).along f = (p.along f).scale r :=
  Price.ext fun _ _ => by simp

theorem scale_over (p : Price X L) (r) (f : K →+* L) :
    (p.scale r).over f = (p.over f).scale r :=
  Price.ext fun _ _ => by simp

theorem over_along (p : Price X L) (f : K →+* L) (g : Y → X) :
    (p.over f).along g = (p.along g).over f :=
  Price.ext fun _ _ => by simp

theorem scale_width (p : Price X K) (τ : Tariff K) (r : ℝ) (hr : 0 < r) (s) :
    (p.scale r).width (τ.times r hr) s = r * p.width τ s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  rw [width,width,dite_eq_left hs,dite_eq_left hs,scale_eval,Tariff.times_side,
    mul_sub, ← mul_div_assoc]
  generalize p.eval (.diag _ hs) (fun _ : Bool => 1) = a
  cases a with
  | bot => rw [coe_mul_bot hr.ne']; simp
  | coe => rfl

theorem scale_gap (p : Price X K) (τ : Tariff K) (r : ℝ) (hr : 0 < r) (x y) :
    (p.scale r).gap (τ.times r hr) x y = r * p.gap τ x y :=
  scale_width ..

theorem CostLE.scale [Finite α] [Finite β] {A : Format X α} {B : Format X β}
    {M : Matrix β α K} {c} (h : p.CostLE A B M c) (hr : 0 ≤ r) :
    (p.scale r).CostLE A B M (↑r * c) := by
  intro _ _ C t
  rw [scale_eval, scale_eval, ← coe_mul_add]
  exact mul_le_mul_of_nonneg_left (h C t) (WithBot.coe_le_coe.mpr hr)

theorem MatrixLaw.scale (hp : p.MatrixLaw τ) (hr : 0 < r) :
    (p.scale r).MatrixLaw (τ.times r hr) := by
  constructor
  intro _ _ _ _ x M
  rw [Tariff.times_op]
  exact (hp.matrix x M).scale hr.le

theorem WeakLaw.scale (hp : p.WeakLaw τ) (hr : 0 < r) :
    (p.scale r).WeakLaw (τ.times r hr) where
  toMatrixLaw := hp.toMatrixLaw.scale hr
  bot_iff := by
    have bot (a : WithBot ℝ) : ↑r * a = ⊥ ↔ a = ⊥ := by
      cases a
      · rw [coe_mul_bot hr.ne']
      · rw [← WithBot.coe_mul]; exact iff_of_false WithBot.coe_ne_bot WithBot.coe_ne_bot
    intros
    rw [scale_eval,bot,hp.bot_iff]
  prod := by intros; rw [scale_eval,scale_eval,scale_eval,hp.prod,coe_mul_add]
  scalar x := by rw [scale_eval,hp.scalar,Tariff.times_charge]
  single x t := by rw [scale_eval,hp.single,Tariff.times_vec]
  direct s hs A hA t := by
    simp only [scale_eval,scale_width,Tariff.times_side,hp.direct]
    rw [← mul_add, soft_scale hr]
  sum_le s hs _ hA t := by
    simp only [scale_eval,scale_width,Tariff.times_side]
    rw [mul_left_comm _ r τ.side, ← mul_add, soft_scale hr]
    exact mul_le_mul_of_nonneg_left (hp.sum_le s hs hA t) (WithBot.coe_le_coe.mpr hr.le)

theorem Law.scale (hp : p.Law τ) (hr : 0 < r) :
    (p.scale r).Law (τ.times r hr) where
  toWeakLaw := hp.toWeakLaw.scale hr
  width_nonneg s := by rw [scale_width]; exact mul_nonneg hr.le (hp.width_nonneg s)
  move x y B t := by
    rw [scale_eval,scale_eval,scale_gap,mul_assoc,WithBot.coe_mul,← coe_mul_add]
    exact mul_le_mul_of_nonneg_left (hp.move x y B t) (WithBot.coe_le_coe.mpr hr.le)

theorem Law.scale_trivial (hp : p.Law .trivial) (hr : 0 < r) :
    (p.scale r).Law .trivial := by
  simpa only [over_id] using (hp.scale hr).over (Tariff.trivial_compatible_times r hr)

end Scale

end Price
end OAI.NumberTheory.Langlands.Tensor
