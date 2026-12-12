module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.AdditiveMaps

/-!
# Positive primitives

Compare Schanuel.Growth (especially Box, PP, PPMore);
adapted to the label-side LabelOperators API.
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

omit [Digit] in
theorem mix_good {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (f : V →+ W) : GoodChart (mixQuot f) where
  zero := by simp
  add _ _ := by simp [add_add_add_comm]
  translate _ _ := rfl

def boxQ (f : ∀ i, X i →+ Y i) (a : T.Obj X) (b : T.Obj Y) : T.Obj Y :=
  T.gradeQ _ (fun i => mix_good (f i)) (T.pack a b)

def boxK (f : ∀ i, X i →+ Y i) (a : T.Obj X) (b : T.Obj Y) : T.Obj X :=
  T.gradeK _ (fun i => mix_good (f i)) (T.pack a b)

theorem arrow_boxQ_iff {g : ∀ i, Y i →+ Z i} :
    T.Map g (T.boxQ f a b) c ↔ T.Map (fun i => (g i).comp (f i)) a c ∧ T.Map g b c := by
  have e : (fun i => (g i).comp (mix_good (f i)).proj) =
      (fun i => ((g i).comp (f i)).coprod (g i)) := by
    funext i
    apply AddMonoidHom.ext
    intro p
    exact map_add (g i) (f i p.1) p.2
  rw [boxQ, T.arrow_gradeQ_iff, e, T.arrow_coprod_iff]

theorem arrow_boxK_iff {g : ∀ i, Z i →+ X i} :
    T.Map g c (T.boxK f a b) ↔ T.Map g c a ∧ T.Map (fun i => (f i).comp (g i)) c b := by
  have e : (fun i => (mix_good (f i)).incl.comp (g i)) =
      (fun i => (g i).prod (-((f i).comp (g i)))) := by
    funext i
    apply AddMonoidHom.ext
    intro z
    exact Prod.ext rfl (add_zero _)
  rw [boxK, T.arrow_gradeK_iff, e, T.arrow_prod_iff]
  exact and_congr_right fun _ => T.arrow_neg_iff

theorem le_boxQ : b' ≤ T.boxQ f a b ↔ T.Map f a b' ∧ b' ≤ b := by
  rw [← T.arrow_id_iff, T.arrow_boxQ_iff, T.arrow_id_iff]; rfl

theorem boxK_le : T.boxK f a b ≤ a' ↔ a ≤ a' ∧ T.Map f a' b := by
  rw [← T.arrow_id_iff, T.arrow_boxK_iff, T.arrow_id_iff]; rfl

instance : Lattice (T.Obj X) where
  inf := T.boxQ (fun _ => .id _)
  sup := T.boxK (fun _ => .id _)
  inf_le_left _ _ := T.arrow_id_iff.mp (T.le_boxQ.mp le_rfl).1
  inf_le_right _ _ := (T.le_boxQ.mp le_rfl).2
  le_inf _ _ _ h k := T.le_boxQ.mpr ⟨T.arrow_id_iff.mpr h, k⟩
  le_sup_left _ _ := (T.boxK_le.mp le_rfl).1
  le_sup_right _ _ := T.arrow_id_iff.mp (T.boxK_le.mp le_rfl).2
  sup_le _ _ _ h k := T.boxK_le.mpr ⟨h, T.arrow_id_iff.mpr k⟩

def forward (f : ∀ i, X i →+ Y i) (a : T.Obj X) : T.Obj Y := T.boxQ f a ⊤

def back (f : ∀ i, X i →+ Y i) (b : T.Obj Y) : T.Obj X := T.boxK f ⊥ b

theorem arrow_forward_iff {g : ∀ i, Y i →+ Z i} :
    T.Map g (T.forward f a) c ↔ T.Map (fun i => (g i).comp (f i)) a c := by
  rw [forward, T.arrow_boxQ_iff, and_iff_left (T.arrow_top ..)]

theorem arrow_back_iff {g : ∀ i, Z i →+ X i} :
    T.Map g c (T.back f b) ↔ T.Map (fun i => (f i).comp (g i)) c b := by
  rw [back, T.arrow_boxK_iff, and_iff_right (T.arrow_bot ..)]

theorem le_forward_iff : b ≤ T.forward f a ↔ T.Map f a b :=
  T.arrow_id_iff.symm.trans T.arrow_forward_iff

theorem back_le_iff : T.back f b ≤ a ↔ T.Map f a b :=
  T.arrow_id_iff.symm.trans T.arrow_back_iff

theorem arrow_forward (f : ∀ i, X i →+ Y i) (a : T.Obj X) :
    T.Map f a (T.forward f a) :=
  T.le_forward_iff.mp le_rfl

theorem arrow_back (f : ∀ i, X i →+ Y i) (b : T.Obj Y) :
    T.Map f (T.back f b) b :=
  T.back_le_iff.mp le_rfl

variable (f)

theorem gc : GaloisConnection (T.back f) (T.forward f) :=
  fun _ _ => T.back_le_iff.trans T.le_forward_iff.symm

theorem forward_mono : Monotone (T.forward f) := (T.gc f).monotone_u

theorem back_mono : Monotone (T.back f) := (T.gc f).monotone_l

@[simp] theorem forward_top : T.forward f ⊤ = ⊤ := (T.gc f).u_top

@[simp] theorem back_bot : T.back f ⊥ = ⊥ := (T.gc f).l_bot

theorem forward_inf (a a' : T.Obj X) :
    T.forward f (a ⊓ a') = T.forward f a ⊓ T.forward f a' :=
  (T.gc f).u_inf

theorem back_sup (b b' : T.Obj Y) :
    T.back f (b ⊔ b') = T.back f b ⊔ T.back f b' :=
  (T.gc f).l_sup

theorem forward_comp (g : ∀ i, Y i →+ Z i) (a : T.Obj X) :
    T.forward (fun i => (g i).comp (f i)) a = T.forward g (T.forward f a) :=
  eq_of_forall_le_iff fun _ => by rw [T.le_forward_iff, T.le_forward_iff, T.arrow_forward_iff]

theorem back_comp (g : ∀ i, Y i →+ Z i) (c : T.Obj Z) :
    T.back (fun i => (g i).comp (f i)) c = T.back f (T.back g c) :=
  eq_of_forall_ge_iff fun _ => by rw [T.back_le_iff, T.back_le_iff, T.arrow_back_iff]

@[simp] theorem forward_id (a : T.Obj X) : T.forward (fun _ => .id _) a = a :=
  eq_of_forall_le_iff fun _ => T.le_forward_iff.trans T.arrow_id_iff

@[simp] theorem back_id (a : T.Obj X) : T.back (fun _ => .id _) a = a :=
  eq_of_forall_ge_iff fun _ => T.back_le_iff.trans T.arrow_id_iff

theorem forward_neg (a : T.Obj X) : T.forward (-f) a = T.forward f a :=
  eq_of_forall_le_iff fun _ => by rw [T.le_forward_iff, T.le_forward_iff, T.arrow_neg_iff]

theorem back_neg (b : T.Obj Y) : T.back (-f) b = T.back f b :=
  eq_of_forall_ge_iff fun _ => by rw [T.back_le_iff, T.back_le_iff, T.arrow_neg_iff]

variable (Y) in
theorem forward_zero (a : T.Obj X) : T.forward 0 a = (⊤ : T.Obj Y) :=
  top_unique (T.le_forward_iff.mpr (T.arrow_zero ..))

variable (X) in
theorem back_zero (b : T.Obj Y) : T.back 0 b = (⊥ : T.Obj X) :=
  bot_unique (T.back_le_iff.mpr (T.arrow_zero ..))

theorem forward_coprod (g : ∀ i, Z i →+ Y i) (a : T.Obj X) (c : T.Obj Z) :
    T.forward (fun i => (f i).coprod (g i)) (T.pack a c) =
      T.forward f a ⊓ T.forward g c :=
  eq_of_forall_le_iff fun _ => by
    rw [T.le_forward_iff, T.arrow_coprod_iff, le_inf_iff, T.le_forward_iff, T.le_forward_iff]

theorem back_prod (g : ∀ i, X i →+ Z i) (b : T.Obj Y) (c : T.Obj Z) :
    T.back (fun i => (f i).prod (g i)) (T.pack b c) =
      T.back f b ⊔ T.back g c :=
  eq_of_forall_ge_iff fun _ => by
    rw [T.back_le_iff, T.arrow_prod_iff, sup_le_iff, T.back_le_iff, T.back_le_iff]

variable {f}

theorem forward_congr (h : ∀ᶠ i in S.U, f i = g i) (a : T.Obj X) :
    T.forward f a = T.forward g a :=
  le_antisymm (T.le_forward_iff.mpr ((T.arrow_forward ..).congr' h))
    (T.le_forward_iff.mpr ((T.arrow_forward ..).congr' (h.mono fun _ hi => hi.symm)))

theorem back_congr (h : ∀ᶠ i in S.U, f i = g i) (b : T.Obj Y) :
    T.back f b = T.back g b :=
  eq_of_forall_ge_iff fun _ => by rw [T.gc f, T.gc g, T.forward_congr h]

theorem gradeQ_eq (e : ∀ i, X i ≃ Y i × Z i) (he : ∀ i, GoodChart (e i)) (a : T.Obj X) :
    T.gradeQ e he a = T.forward (fun i => (he i).proj) a :=
  eq_of_forall_le_iff fun _ => by
    rw [T.le_forward_iff, ← T.arrow_id_iff, T.arrow_gradeQ_iff]; rfl

theorem gradeK_eq (e : ∀ i, X i ≃ Y i × Z i) (he : ∀ i, GoodChart (e i)) (a : T.Obj X) :
    T.gradeK e he a = T.back (fun i => (he i).incl) a :=
  eq_of_forall_ge_iff fun _ => by
    rw [T.back_le_iff, ← T.arrow_id_iff, T.arrow_gradeK_iff]; rfl

theorem size_nonneg (a : T.Obj X) : 0 ≤ T.size a :=
  T.size_bot.symm.trans_le (T.size_strictMono.monotone bot_le)

theorem size_le (a : T.Obj X) : T.size a ≤ S.span X :=
  (T.size_strictMono.monotone le_top).trans_eq T.size_top

theorem eq_of_size_le (h : a ≤ a') (k : T.size a' ≤ T.size a) : a = a' :=
  Classical.byContradiction fun h' => not_le_of_gt (T.size_strictMono (h.lt_of_ne h')) k

theorem boxQ_eq (f : ∀ i, X i →+ Y i) (a : T.Obj X) (b : T.Obj Y) :
    T.boxQ f a b = T.forward f a ⊓ b :=
  eq_of_forall_le_iff fun _ => by rw [T.le_boxQ, le_inf_iff, T.le_forward_iff]

theorem boxK_eq (f : ∀ i, X i →+ Y i) (a : T.Obj X) (b : T.Obj Y) :
    T.boxK f a b = a ⊔ T.back f b :=
  eq_of_forall_ge_iff fun _ => by rw [T.boxK_le, sup_le_iff, T.back_le_iff]

/-- Exchange identity. -/
theorem size_exchange (f : ∀ i, X i →+ Y i) (a : T.Obj X) (b : T.Obj Y) :
    T.size (T.forward f a ⊓ b) + T.size (a ⊔ T.back f b) = T.size a + T.size b := by
  rw [← T.boxQ_eq, ← T.boxK_eq, boxQ, boxK, T.size_grade, T.size_pack]

theorem valuation (a a' : T.Obj X) :
    T.size (a ⊓ a') + T.size (a ⊔ a') = T.size a + T.size a' := by
  simpa using T.size_exchange (fun _ => .id _) a a'

end OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators
