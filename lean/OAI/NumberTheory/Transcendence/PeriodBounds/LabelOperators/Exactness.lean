module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.PositivePrimitives

/-!
# Exactness

* Rank formula for an eventually exact pair.
* Exchange (Beck-Chevalley) in an eventually exact square.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators

open LimitStates Filter Function

variable {ι : Type} [Digit] {S : Scale ι} (T : LabelOperators S)
variable {X Y Z W : ι → Type}
  [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
  [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
  [∀ i, Alphabet (Z i)] [∀ i, AddCommGroup (Z i)] [S.Narrow Z]
  [∀ i, Alphabet (W i)] [∀ i, AddCommGroup (W i)] [S.Narrow W]
variable {a a' : T.Obj X} {b b' : T.Obj Y} {c : T.Obj Z}
variable {f g : ∀ i, X i →+ Y i}

section Endpoints

theorem size_back_of_bot (hf : T.forward f ⊥ = ⊥) (b : T.Obj Y) :
    T.size (T.back f b) = T.size b := by
  simpa only [hf, bot_inf_eq, bot_sup_eq, T.size_bot, zero_add] using T.size_exchange f ⊥ b

theorem size_forward_of_top (hf : T.back f ⊤ = ⊤) (a : T.Obj X) :
    T.size (T.forward f a) = T.size a + (S.span Y - S.span X) := by
  have h := T.size_exchange f a ⊤
  rw [hf, sup_top_eq, inf_top_eq, T.size_top, T.size_top] at h
  linarith only [h]

theorem size_short_all {g : ∀ i, Y i →+ Z i}
    (hf : ∀ i, Injective (f i)) (hg : ∀ i, Surjective (g i)) (h : ∀ i, Exact (f i) (g i))
    (b : T.Obj Y) :
    T.size (T.forward g b) + T.size (T.back f b) = T.size b := by
  choose e he hi hp using fun i => exists_goodChart_of_exact _ _ (hf i) (hg i) (h i)
  have hsum := T.size_grade _ he b
  rw [T.gradeQ_eq, T.gradeK_eq, funext hp, funext hi] at hsum
  exact hsum

private theorem back_top_all {g : ∀ i, Y i →+ Z i}
    (hf : ∀ i, Injective (f i)) (hg : ∀ i, Surjective (g i)) (h : ∀ i, Exact (f i) (g i)) :
    T.back f ⊤ = ⊤ := by
  choose e he hi hp using fun i => exists_goodChart_of_exact _ _ (hf i) (hg i) (h i)
  have hsum := T.size_short_all hf hg h ⊤
  rw [forward_top, T.size_top, T.size_top, S.span_equiv e, Scale.span_prod] at hsum
  apply T.eq_of_size_le le_top
  rw [T.size_top, add_left_cancel hsum]

private theorem subtype_top (K : ∀ i, AddSubgroup (Y i)) :
    T.back (fun i => (K i).subtype) ⊤ = ⊤ :=
  T.back_top_all (g := fun i => QuotientAddGroup.mk' (K i))
    (fun _ => Subtype.val_injective) (fun _ => QuotientAddGroup.mk'_surjective _)
    fun i x => by
      change (x : Y i ⧸ K i) = 0 ↔ ∃ y : K i, (y : Y i) = x
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩

theorem size_forward_ker (f : ∀ i, X i →+ Y i) (a : T.Obj X) :
    T.size (T.forward f a) + T.size (T.back (fun i => (f i).ker.subtype) a) =
      T.size a + (S.span Y - S.span (fun i => (f i).range)) := by
  have h := T.size_short_all (f := fun i => (f i).ker.subtype)
      (g := fun i => (f i).rangeRestrict) (fun _ => Subtype.val_injective)
      (fun _ => AddMonoidHom.rangeRestrict_surjective _)
      (fun i x => ⟨fun hx => ⟨⟨x,congrArg Subtype.val hx⟩,rfl⟩,
       by rintro ⟨y,rfl⟩; exact Subtype.ext y.property⟩)
      a
  change T.size (T.forward (fun i => ((f i).range.subtype).comp (f i).rangeRestrict) a) + _ = _
  rw [T.forward_comp, T.size_forward_of_top (T.subtype_top _), add_right_comm, h]

theorem size_forward_bot (f : ∀ i, X i →+ Y i) :
    T.size (T.forward f ⊥) = S.span Y - S.span (fun i => (f i).range) := by
  simpa [T.size_bot] using T.size_forward_ker f ⊥

theorem size_back_top (f : ∀ i, X i →+ Y i) :
    T.size (T.back f ⊤) = S.span (fun i => (f i).range) := by
  have h := T.size_exchange f ⊥ ⊤
  rw [inf_top_eq, bot_sup_eq, T.size_forward_bot, T.size_bot, T.size_top] at h
  linarith only [h]

end Endpoints

omit [Digit] [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] in
theorem span_congr (h : ∀ᶠ i in S.U, Nonempty (X i ≃ Y i)) :
    S.span X = S.span Y := by
  apply tendsto_nhds_unique (S.tendsto_span X) ((S.tendsto_span Y).congr' ?_)
  filter_upwards [h] with i hi
  rw [width_congr hi.some]

omit [∀ i, Alphabet (X i)] [S.Narrow X] in
theorem span_range_surjective (hf : ∀ᶠ i in S.U, Surjective (f i)) :
    S.span (fun i => (f i).range) = S.span Y := by
  apply span_congr
  filter_upwards [hf] with i hi
  exact ⟨Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun y => ⟨⟨y,hi y⟩,rfl⟩⟩⟩

theorem forward_bot_surjective (hf : ∀ᶠ i in S.U, Surjective (f i)) : T.forward f ⊥ = ⊥ := by
  symm
  apply T.eq_of_size_le bot_le
  rw [T.size_bot, T.size_forward_bot, span_range_surjective hf, sub_self]

theorem size_back_surjective (hf : ∀ᶠ i in S.U, Surjective (f i)) (b : T.Obj Y) :
    T.size (T.back f b) = T.size b :=
  T.size_back_of_bot (T.forward_bot_surjective hf) b

theorem back_top_injective (hf : ∀ᶠ i in S.U, Injective (f i)) : T.back f ⊤ = ⊤ := by
  apply T.eq_of_size_le le_top
  rw [T.size_top, T.size_back_top]
  refine (span_congr ?_).le
  filter_upwards [hf] with i hi
  exact ⟨Equiv.ofInjective _ hi⟩

theorem size_forward_injective (hf : ∀ᶠ i in S.U, Injective (f i)) (a : T.Obj X) :
    T.size (T.forward f a) = T.size a + (S.span Y - S.span X) :=
  T.size_forward_of_top (T.back_top_injective hf) a

theorem forward_back_surjective (hf : ∀ᶠ i in S.U, Surjective (f i)) (b : T.Obj Y) :
    T.forward f (T.back f b) = b := by
  symm
  apply T.eq_of_size_le ((T.gc f).le_u_l b)
  rw [← T.size_back_surjective hf, (T.gc f).l_u_l_eq_l, T.size_back_surjective hf]

theorem back_forward_injective (hf : ∀ᶠ i in S.U, Injective (f i)) (a : T.Obj X) :
    T.back f (T.forward f a) = a := by
  apply T.eq_of_size_le ((T.gc f).l_u_le a)
  rw [← add_le_add_iff_right (S.span Y - S.span X),
      ← T.size_forward_injective hf, ← T.size_forward_injective hf, (T.gc f).u_l_u_eq_u]

theorem size_exact {g : ∀ i, Y i →+ Z i} (h : ∀ᶠ i in S.U, Exact (f i) (g i)) (b : T.Obj Y) :
    T.size (T.forward g b) + T.size (T.back f b) = T.size b + T.size (T.forward g ⊥) := by
  classical
  let u (i) : X i →+ (g i).ker :=
    if hi : Exact (f i) (g i) then
      (f i).codRestrict _ (fun _ => hi.apply_apply_eq_zero _) else 0
  have hu : ∀ᶠ i in S.U, Surjective (u i) := by
    filter_upwards [h] with i hi
    unfold u; rw [dite_eq_left hi]
    intro y
    obtain ⟨x,hx⟩ := (hi y).mp y.property
    exact ⟨x,Subtype.ext hx⟩
  have e : ∀ᶠ i in S.U, f i = (g i).ker.subtype.comp (u i) := by
    filter_upwards [h] with i hi
    unfold u; rw [dite_eq_left hi]; rfl
  rw [T.back_congr (g := fun i => (g i).ker.subtype.comp (u i)) e,
    T.back_comp, T.size_back_surjective hu, T.size_forward_ker, T.size_forward_bot]

theorem size_right_exact {g : ∀ i, Y i →+ Z i}
    (hg : ∀ᶠ i in S.U, Surjective (g i)) (h : ∀ᶠ i in S.U, Exact (f i) (g i)) (b : T.Obj Y) :
    T.size (T.forward g b) + T.size (T.back f b) = T.size b := by
  rw [T.size_exact h, T.forward_bot_surjective hg, T.size_bot, add_zero]

private theorem detect {x y : T.Obj X}
    (h : ∀ b, T.size (b ⊓ x) = T.size (b ⊓ y)) : x = y := by
  have hx : y ⊓ x = y := T.eq_of_size_le inf_le_left (by rw [h, inf_idem])
  have hy : x ⊓ y = x := T.eq_of_size_le inf_le_left (by rw [← h, inf_idem])
  exact hy.symm.trans ((inf_comm ..).trans hx)

/-- Switch pushforward and pullback over a weak fiber product. -/
theorem beck {g : ∀ i, Z i →+ Y i} {u : ∀ i, W i →+ X i} {v : ∀ i, W i →+ Z i}
    (h : ∀ᶠ i in S.U, Exact ((u i).prod (v i)) ((f i).coprod (-g i))) (a : T.Obj X) :
    T.back g (T.forward f a) = T.forward v (T.back u a) := by
  let L := T.back g (T.forward f a)
  let R := T.forward v (T.back u a)

  let d := fun i => (f i).coprod ((-g) i)
  have aux (b : T.Obj Z) :
      T.size (b ⊓ L) - T.size (b ⊓ R) =
      T.size a + T.size (T.forward d ⊥) - T.size (T.forward f a) + T.size L -
      T.size (T.back u a) := by
    have ex := T.size_exact (f := fun i => (u i).prod (v i)) (g := d) h (T.pack a b)
    have h₁ := T.size_exchange g b (T.forward f a)
    have h₂ := T.size_exchange v (T.back u a) b
    unfold d at *
    rw [T.forward_coprod, T.forward_neg, T.back_prod, T.size_pack] at ex
    rw [inf_comm] at h₁ h₂
    unfold R L
    linarith only [ex, h₁, h₂, T.valuation b (T.back g (T.forward f a))]
  apply T.detect
  intro b
  change T.size (b ⊓ L) = T.size (b ⊓ R)
  rw [← sub_eq_zero, aux, ← aux ⊥, bot_inf_eq, bot_inf_eq, sub_self]

end OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators
