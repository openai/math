module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.Wire
public import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.Products


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows

open LimitStates Filter Function

variable {ι : Type} [Digit] {S : Scale ι} {C : LabelOperators S}
  {A B D : Band S} {a : Val C A} {b : Val C B} {d : Val C D}
  {f : Hom A B}

lemma Arr.map (h : Arr f a b) : C.Map f.tr b a := h

lemma arr_id {a' : Val C A} : Arr (.id A) a a' ↔ a ≤ a' := by
  rw [Arr, Hom.tr_id, C.arrow_id_iff]

lemma Arr.id (a : Val C A) : Arr (.id A) a a := arr_id.mpr le_rfl

lemma Arr.mono {a' : Val C A} {b' : Val C B} (h : Arr f a b) (ha : a' ≤ a) (hb : b ≤ b') :
    Arr f a' b' :=
  (h.map.mono_left hb).anti_right ha

lemma Arr.comp {g : Hom B D} (hg : Arr g b d) (hf : Arr f a b) : Arr (g.comp f) a d := by
  rw [Arr, Hom.tr_comp]
  exact hf.map.comp hg.map

lemma Arr.germ {g : Hom A B} (hf : Arr f a b) (e : f.Germ g) : Arr g a b :=
  hf.map.congr' (e.mono fun _ => congrArg (PairedData.tr _ _))

lemma Arr.congr {g : Hom A B} (hf : Arr f a b) (e : ∀ i, f i = g i) : Arr g a b :=
  hf.germ (Eventually.of_forall e)

lemma Arr.add {g : Hom A B} (hf : Arr f a b) (hg : Arr g a b) : Arr (f + g) a b := by
  rw [Arr, Hom.tr_add]
  exact hf.map.add hg.map

lemma Arr.neg (hf : Arr f a b) : Arr (-f) a b := by
  rw [Arr, Hom.tr_neg]
  exact hf.map.neg

lemma Arr.zero (a : Val C A) (b : Val C B) : Arr 0 a b := by
  rw [Arr, Hom.tr_zero]; exact C.arrow_zero ..

lemma Arr.bot (f : Hom A B) (b : Val C B) : Arr f ⊥ b := C.arrow_bot ..

lemma Arr.top (f : Hom A B) (a : Val C A) : Arr f a ⊤ := C.arrow_top ..

lemma Arr.sum {J : Type} (s : Finset J) (f : J → Hom A B) (hf : ∀ j ∈ s, Arr (f j) a b) :
    Arr (∑ j ∈ s, f j) a b := by
  let tr : Hom A B →+ (∀ i, B.X i →+ A.X i) :=
    { toFun := Hom.tr, map_zero' := Hom.tr_zero, map_add' := Hom.tr_add }
  change C.Map (tr (∑ j ∈ s, f j)) b a
  rw [map_sum]
  exact LabelOperators.Map.sum hf

/-! ## Products -/

lemma Arr.fst (a : Val C A) (b : Val C B) : Arr (.fst A B) (pair a b) a := by
  rw [Arr, Hom.tr_fst]; exact C.arrow_inl ..

lemma Arr.snd (a : Val C A) (b : Val C B) : Arr (.snd A B) (pair a b) b := by
  rw [Arr, Hom.tr_snd]; exact C.arrow_inr ..

lemma Arr.inl (a : Val C A) (b : Val C B) : Arr (.inl A B) a (pair a b) := by
  rw [Arr, Hom.tr_inl]; exact C.arrow_fst ..

lemma Arr.inr (a : Val C A) (b : Val C B) : Arr (.inr A B) b (pair a b) := by
  rw [Arr, Hom.tr_inr]; exact C.arrow_snd ..

lemma arr_pair {f : Hom A (B.prod D)} :
    Arr f a (pair b d) ↔ Arr ((Hom.fst B D).comp f) a b ∧ Arr ((Hom.snd B D).comp f) a d := by
  simp only [Arr, Hom.tr_comp, Hom.tr_fst, Hom.tr_snd]
  exact C.arrow_from_pack

lemma pair_arr {f : Hom (A.prod B) D} :
    Arr f (pair a b) d ↔ Arr (f.comp (.inl A B)) a d ∧ Arr (f.comp (.inr A B)) b d := by
  simp only [Arr, Hom.tr_comp, Hom.tr_inl, Hom.tr_inr]
  exact C.arrow_to_pack

lemma arr_prod {g : Hom A D} : Arr (f.prod g) a (pair b d) ↔ Arr f a b ∧ Arr g a d := by
  rw [Arr, Hom.tr_prod]
  exact C.arrow_coprod_iff

lemma arr_coprod {f : Hom A D} {g : Hom B D} :
    Arr (f.coprod g) (pair a b) d ↔ Arr f a d ∧ Arr g b d := by
  rw [Arr, Hom.tr_coprod]
  exact C.arrow_prod_iff

lemma Arr.prod {g : Hom A D} (hf : Arr f a b) (hg : Arr g a d) :
    Arr (f.prod g) a (pair b d) :=
  arr_prod.mpr ⟨hf, hg⟩

lemma Arr.coprod {f : Hom A D} {g : Hom B D} (hf : Arr f a d) (hg : Arr g b d) :
    Arr (f.coprod g) (pair a b) d :=
  arr_coprod.mpr ⟨hf, hg⟩

section
variable {J K : Type} [Finite J] [Finite K] {F : J → Band S} {G : K → Band S}
  {x : ∀ j, Val C (F j)} {y : ∀ k, Val C (G k)}

lemma Arr.eval (x : ∀ j, Val C (F j)) (j : J) :
    Arr (.eval F j) (pile x) (x j) := by
  classical
  rw [Arr, Hom.tr_eval]
  exact C.arrow_single ..

lemma Arr.single [DecidableEq J] (x : ∀ j, Val C (F j)) (j : J) :
    Arr (.single F j) (x j) (pile x) := by
  rw [Arr, Hom.tr_single]
  exact C.arrow_eval ..

lemma arr_pile {f : Hom A (.pi F)} :
    Arr f a (pile x) ↔ ∀ j, Arr ((Hom.eval F j).comp f) a (x j) := by
  classical
  simp only [Arr, Hom.tr_comp, Hom.tr_eval]
  exact C.arrow_from_packPi

lemma pile_arr [DecidableEq J] {f : Hom (.pi F) A} :
    Arr f (pile x) a ↔ ∀ j, Arr (f.comp (.single F j)) (x j) a := by
  simp only [Arr, Hom.tr_comp, Hom.tr_single]
  exact C.arrow_to_packPi

lemma pile_block [DecidableEq J] {f : Hom (.pi F) (.pi G)} :
    Arr f (pile x) (pile y) ↔
      ∀ j k, Arr (((Hom.eval G k).comp f).comp (.single F j)) (x j) (y k) := by
  rw [arr_pile, forall_comm (α := J)]
  exact forall_congr' fun _ => pile_arr

lemma arr_column {f : ∀ j, Hom A (F j)} :
    Arr (.column f) a (pile x) ↔ ∀ j, Arr (f j) a (x j) :=
  arr_pile

end

/-! ## Adjunction -/

lemma arr_push {g : Hom B D} : Arr g (push f a) d ↔ Arr (g.comp f) a d := by
  unfold Arr
  rw [Hom.tr_comp]; exact C.arrow_back_iff

lemma arr_pull {g : Hom B D} : Arr f a (pull g d) ↔ Arr (g.comp f) a d := by
  unfold Arr
  rw [Hom.tr_comp]; exact C.arrow_forward_iff

lemma push_le : push f a ≤ b ↔ Arr f a b := C.back_le_iff

lemma le_pull : a ≤ pull f b ↔ Arr f a b := C.le_forward_iff

lemma adjunction (f : Hom A B) : GaloisConnection (push (C := C) f) (pull f) := C.gc f.tr

lemma arr_to_push (f : Hom A B) (a : Val C A) : Arr f a (push f a) := push_le.mp le_rfl

lemma arr_from_pull (f : Hom A B) (b : Val C B) : Arr f (pull f b) b := le_pull.mp le_rfl

variable (f) in
lemma push_unique (h : ∀ {D : Band S} (g : Hom B D) d, Arr g b d ↔ Arr (g.comp f) a d) :
    b = push f a :=
  eq_of_forall_ge_iff fun _ => by rw [← arr_id, h, ← arr_push, arr_id]

variable (f) in
lemma pull_unique (h : ∀ {D : Band S} (g : Hom D A) d, Arr g d a ↔ Arr (f.comp g) d b) :
    a = pull f b :=
  eq_of_forall_le_iff fun _ => by rw [← arr_id, h, ← arr_pull, arr_id]

lemma push_id (a : Val C A) : push (.id A) a = a := by
  rw [push, Hom.tr_id, C.back_id]

lemma pull_id (a : Val C A) : pull (.id A) a = a := by
  rw [pull, Hom.tr_id, C.forward_id]

lemma push_comp (g : Hom B D) (f : Hom A B) (a : Val C A) :
    push (g.comp f) a = push g (push f a) := by
  rw [push, Hom.tr_comp]; exact C.back_comp ..

lemma pull_comp (g : Hom B D) (f : Hom A B) (d : Val C D) :
    pull (g.comp f) d = pull f (pull g d) := by
  rw [pull, Hom.tr_comp]; exact C.forward_comp ..

lemma Arr.image {A' B' : Band S} {f' : Hom A' B'}
    (h : Arr f a b) {g : Hom A A'} {k : Hom B B'} (sq : (k.comp f).Germ (f'.comp g)) :
    Arr f' (push g a) (push k b) :=
  arr_push.mpr (((arr_to_push k b).comp h).germ sq)

lemma Arr.preimage {A' B' : Band S} {f' : Hom A' B'}
    (h : Arr f a b) {g : Hom A' A} {k : Hom B' B} (sq : (f.comp g).Germ (k.comp f')) :
    Arr f' (pull g a) (pull k b) :=
  arr_pull.mpr ((h.comp (arr_from_pull g a)).germ sq)

section
variable (f)

lemma push_mono : Monotone (push (C := C) f) := C.back_mono ..

lemma pull_mono : Monotone (pull (C := C) f) := C.forward_mono ..

lemma push_bot : push (C := C) f ⊥ = ⊥ := C.back_bot ..

lemma pull_top : pull (C := C) f ⊤ = ⊤ := C.forward_top ..

lemma push_sup (a a' : Val C A) : push f (a ⊔ a') = push f a ⊔ push f a' := C.back_sup ..

lemma pull_inf (b b' : Val C B) : pull f (b ⊓ b') = pull f b ⊓ pull f b' :=
  C.forward_inf ..

lemma push_lub {s} (h : IsLUB s a) : IsLUB (push f '' s) (push f a) :=
  (adjunction f).isLUB_l_image h

lemma pull_glb {s} (h : IsGLB s b) : IsGLB (pull f '' s) (pull f b) :=
  (adjunction f).dual.isLUB_l_image h

lemma push_coprod (g : Hom D B) (a : Val C A) (d : Val C D) :
    push (f.coprod g) (pair a d) = push f a ⊔ push g d := by
  rw [push, Hom.tr_coprod]; exact C.back_prod ..

lemma pull_prod (g : Hom A D) (b : Val C B) (d : Val C D) :
    pull (f.prod g) (pair b d) = pull f b ⊓ pull g d := by
  rw [pull, Hom.tr_prod]; exact C.forward_coprod ..

lemma push_formula (a : Val C A) :
    push (.coprod f (.id B)) (pair a ⊥) = push f a := by
  rw [push_coprod, push_bot, sup_bot_eq]

lemma pull_formula (b : Val C B) :
    pull (.prod (.id A) f) (pair ⊤ b) = pull f b := by
  rw [pull_prod, pull_top, top_inf_eq]

end

lemma sup_formula (a a' : Val C A) :
    push (.coprod (.id A) (.id A)) (pair a a') = a ⊔ a' := by
  rw [push_coprod, push_id, push_id]

lemma inf_formula (a a' : Val C A) :
    pull (.prod (.id A) (.id A)) (pair a a') = a ⊓ a' := by
  rw [pull_prod, pull_id, pull_id]

lemma row_test {g : Hom B D} :
    Arr g (push f a) d ↔ Arr (.coprod (g.comp f) g) (pair a ⊥) d := by
  rw [arr_push, arr_coprod, and_iff_left (Arr.bot ..)]

lemma column_test {g : Hom B D} :
    Arr f a (pull g d) ↔ Arr (.prod f (g.comp f)) a (pair ⊤ d) := by
  rw [arr_pull, arr_prod, and_iff_right (Arr.top ..)]

/-! ## Induced arrows -/

lemma Arr.lift (h : Arr f a b) {k : Hom D B} (hk : ∀ i, Injective (k i))
    (hp : ∀ i, (f i).range ≤ (k i).range) :
    ∃ g, k.comp g = f ∧ Arr g a (pull k b) := by
  let u (i : ι) := (f i).codRestrict (k i).range fun x => hp i ⟨x, rfl⟩
  let g : Hom A D :=
    .of fun i => (AddMonoidHom.ofInjective (hk i)).symm.toAddMonoidHom.comp (u i)
  have e : k.comp g = f :=
    Hom.ext fun i => AddMonoidHom.ext fun x =>
      AddMonoidHom.apply_ofInjective_symm (hk i) (u i x)
  exact ⟨g, e, arr_pull.mpr (e.symm ▸ h)⟩

lemma Arr.descend (h : Arr f a b) {q : Hom A D} (hq : ∀ i, Surjective (q i))
    (hp : ∀ i, (q i).ker ≤ (f i).ker) :
    ∃ g : Hom D B, g.comp q = f ∧ Arr g (push q a) b := by
  let g : Hom D B := .of fun i => (q i).liftOfSurjective (hq i) ⟨f i, hp i⟩
  have e : g.comp q = f :=
    Hom.ext fun _ => AddMonoidHom.liftOfRightInverse_comp ..
  exact ⟨g, e, arr_push.mpr (e.symm ▸ h)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows
