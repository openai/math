module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pivot

/-!
# Cutting suffixes on an axis block

The square reading which takes high words on some axes, is zero on
others. Its chart is
* high words on the axes (values in reduction kernel);
* low reductions there, together with the remaining axes.

The two parts determine the reading and its complement respectively.
Horizontally we get a suffix projection matrix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open PageMatrix OpMat

variable {I J T : Type} {P : Spread} {U : UFrame T}

structure LineCut (K : Kit P U) (s : I → Bool) (e : J ↪ I) where
  b : T → ℕ
  le (j t) : b t ≤ K.n (s (e j)) t

namespace LineCut

open ArithmeticGeometry.Langlands

variable {K : Kit P U} {s : I → Bool} {e : J ↪ I}
  (c : LineCut K s e)

abbrev Reduced (t : T) :=
  ∀ j, Word (P.sheet (s (e j))).K (c.b t)

abbrev High (t : T) :=
  ∀ j, {x : K.Cell (s (e j)) t // Word.reduce (c.le j t) x = 0}

abbrev Other (t : T) :=
  c.Reduced t × (∀ i : Pivot.Other e, K.Cell (s i.1) t)

def high (t : T) (x : K.Grid s t) : c.High t := fun j =>
  ⟨(P.sheet _).codec.high (c.le j t) (x (e j)), Codec.reduce_high ..⟩

def other (t : T) (x : K.Grid s t) : c.Other t :=
  ⟨fun j => Word.reduce (c.le j t) (x (e j)), Pivot.rest e x⟩

variable [Fintype J]

theorem bijective (t) :
    Function.Bijective (fun x => (c.high t x, c.other t x)) := by
  constructor
  · intro x y h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨hl, hr⟩ := Prod.mk.inj h₂
    refine Pivot.ext e (fun j => ?_) hr
    have hh := congrArg Subtype.val (congrFun h₁ j)
    dsimp only [high, Codec.high, Codec.low] at hh
    rw [congrFun hl j] at hh
    exact sub_left_inj.mp hh
  · rintro ⟨h, l, r⟩
    let z : ∀ j, K.Cell (s (e j)) t :=
      fun j => (h j).val + (P.sheet _).codec.shift _ (l j)
    have slide : Pivot.Slide e (fun (x : K.Grid s t) j => x (e j)) :=
      fun _ _ _ _ => rfl
    obtain ⟨x, hx⟩ := slide.bijective.2 (z, r)
    obtain ⟨hz, hr⟩ := Prod.mk.inj hx
    have hl (j) : Word.reduce (c.le j t) (x (e j)) = l j := by
      rw [congrFun hz j]
      dsimp only [z]
      rw [map_add, Codec.reduce_shift, (h j).property, zero_add]
    refine ⟨x, Prod.ext (show c.high t x = h from funext fun j => ?_)
      (Prod.ext (funext hl) hr)⟩
    apply Subtype.ext
    dsimp only [high, Codec.high, Codec.low]
    rw [hl, congrFun hz j]
    exact add_sub_cancel_right _ _

/-- Number of possibilities on suffix and prefix. -/
theorem card_mul [Finite I] (t : T) :
    Nat.card (c.High t) * Nat.card (c.Reduced t) =
    Nat.card (∀ j, K.Cell (s (e j)) t) := by
  have slide : Pivot.Slide e (fun (x : K.Grid s t) j => x (e j)) := fun _ _ _ _ => rfl
  have h := Nat.card_congr
    ((Equiv.ofBijective _ (c.bijective t)).symm.trans (Equiv.ofBijective _ slide.bijective))
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, ← mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

variable [DecidableEq I]

def square (M : T → Type) : K.Square s M :=
  K.printAt s e (fun j => (K.get s (e j)).mul (K.high _ c.b))

variable (M : T → Type)

theorem square_apply (t a x) :
    c.square M t a x = Pivot.fill e (fun j => (c.high t x j).val) := by
  rw [square, K.printAt_apply, Pivot.fill]
  simp only [Post.mul_apply, Kit.get_apply, Kit.high_apply K (c.le _ _), high]

theorem square_eq (t a x y) (h : c.high t x = c.high t y) :
    c.square M t a x = c.square M t a y := by
  rw [square_apply, square_apply, h]

theorem square_diff (t a x y) (h : c.other t x = c.other t y) :
    (1-c.square M) t a x = (1-c.square M) t a y := by
  obtain ⟨hl, hr⟩ := Prod.mk.inj h
  simp only [Post.sub_apply, Post.one_apply, square_apply]
  refine Pivot.ext e (fun j => ?_) ((Pivot.rest_eq e).mpr fun i hi => ?_)
  · simp only [Pi.sub_apply, Pivot.fill_in, high, Codec.high, Codec.low, sub_sub_cancel]
    rw [congrFun hl j]
  · simp [Pivot.fill_out e _ hi, (Pivot.rest_eq e).mp hr i hi]

variable {M} {R : Type} [Ring R] [Fintype I] [DecidableEq J]

theorem square_block (p : Postal K M R) (b : Bool) (h : ∀ j, s (e j) = b) :
    p.square s (c.square M) = box e (sc J (p.hi b c.b)) := by
  rw [square, box_eq]
  apply p.square_printAt
  intro j
  have he : p.ev (K.high (s (e j)) c.b) = p.hi b c.b := by rw [h]; rfl
  rw [p.col_mul, p.col_get, he, Matrix.mul_assoc, ← inc_cell]
  rw [Matrix.mul_assoc]
  congr 1
  symm
  apply sc_shift
  intro k l
  simp only [inc, Matrix.submatrix_apply, Matrix.one_apply]
  split
  · exact Commute.one_right _
  · exact Commute.zero_right _

end LineCut

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
