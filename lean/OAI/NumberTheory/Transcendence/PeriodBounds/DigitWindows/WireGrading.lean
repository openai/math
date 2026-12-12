module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.Arrows
public import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.Exactness

/-!
# Wire size and grading

Via rank formulas in `LabelOperators.Exact`. Adapting code/ideas from there
and related modules (see also `DigitWindows.Arrows` for credit). This is for
arbitrary `LabelOperators`; the *Arithmetic estimates* statements themselves also need, in particular,
the connection with actual stabilized states.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows

open LimitStates Filter Function

variable {ι : Type} [Digit] {S : Scale ι} {C : LabelOperators S}
  {A B D : Band S} {a : Val C A} {b : Val C B}
  {f : Hom A B}

lemma Band.span_eq (A : Band S) : A.span = S.span A.X :=
  (S.span_equiv fun i => (A.duet i).iso.some.toEquiv).symm

lemma size_top : C.size (⊤ : Val C A) = A.span := by rw [C.size_top, Band.span_eq]

lemma size_le (a : Val C A) : C.size a ≤ A.span := (C.size_le a).trans_eq A.span_eq.symm

lemma room_nonneg (a : Val C A) : 0 ≤ room a := by
  rw [room, size_top]; exact sub_nonneg.mpr (size_le a)

lemma room_le (a : Val C A) : room a ≤ A.span := by
  rw [room, size_top]; exact sub_le_self _ (C.size_nonneg a)

/-! ## Grading -/

lemma SES.dual {f : Hom A B} {g : Hom B D} {i : ι} (h : SES (f i) (g i)) :
    SES (g.tr i) (f.tr i) :=
  ⟨(g.injective_tr i).mpr h.2.2, PairedData.exact_tr _ _ _ h.2.1, (f.surjective_tr i).mpr h.1⟩

lemma cut_exists {g : Hom B D} (h : ∀ i, SES (f i) (g i)) : Nonempty (Cut f g) := by
  choose e he he₁ he₂ using fun i => exists_goodChart_of_exact _ _
    (h i).dual.1 (h i).dual.2.2 (h i).dual.2.1
  exact ⟨e, he, he₂, he₁⟩

lemma cut_grade {g : Hom B D} (e : Cut f g) (b : Val C B) :
    pull f b = C.gradeQ e.chart e.good b ∧ push g b = C.gradeK e.chart e.good b := by
  rw [C.gradeQ_eq, C.gradeK_eq, funext e.proj, funext e.incl]
  exact ⟨rfl, rfl⟩

lemma push_top (h : f.Epi) : push (C := C) f ⊤ = ⊤ :=
  C.back_top_injective h.tr

lemma pull_bot (h : f.Mono) : pull (C := C) f ⊥ = ⊥ :=
  C.forward_bot_surjective h.tr

lemma pull_push (h : f.Mono) (a : Val C A) : pull f (push f a) = a :=
  C.forward_back_surjective h.tr a

lemma push_pull (h : f.Epi) (b : Val C B) : push f (pull f b) = b :=
  C.back_forward_injective h.tr b

lemma size_push_of_mono (h : f.Mono) (a : Val C A) : C.size (push f a) = C.size a :=
  C.size_back_surjective h.tr a

lemma push_iso (e : ∀ i, A.W i ≃+ B.W i) (a : Val C A) :
    push (Hom.iso (B := B) e) a =
      C.run (fun i => (PairedData.trIso (A.duet i) (B.duet i) (e i)).symm) a := by
  apply C.eq_of_size_le
  · exact push_le.mpr (C.arrow_run_symm
      (fun i => (PairedData.trIso (A.duet i) (B.duet i) (e i)).symm) a)
  · rw [C.size_run, size_push_of_mono]
    exact Eventually.of_forall fun i => (e i).injective

/-! A base-change rule for an eventually weak cartesian square, in
wire coordinates. In particular this deals with coherence of
iterated grading.
-/

lemma beck {R : Band S} {g : Hom D B} {k : Hom R A} {q : Hom R D}
    (h : ∀ᶠ i in S.U, Exact ((k.prod (-q)) i) ((f.coprod g) i))
    (a : Val C A) : pull g (push f a) = push q (pull k a) := by
  symm
  refine C.beck ?_ a
  filter_upwards [h] with i hi
  have h' : Exact ((f.coprod g).tr i) ((k.prod (-q)).tr i) := PairedData.exact_tr _ _ _ hi
  rw [Hom.tr_coprod, Hom.tr_prod, Hom.tr_neg] at h'
  exact h'

/-- Assign a grade on a subquotient by first restricting then projecting.
It is consistent with taking further quotients (`push_comp`), and also
with restricting further. Here `(u,f)` presents the larger subquotient;
`(u.comp k,q)` the smaller. -/
lemma swap {A' B' : Band S} {g : Hom B' B}
    {k : Hom A' A} {q : Hom A' B'} (hg : g.Mono)
    (sq : (g.comp q).Germ (f.comp k))
    (full : ∀ᶠ i in S.U, ∀ x, f i x ∈ (g i).range → x ∈ (k i).range)
    (u : Hom A D) (d : Val C D) :
    pull g (push f (pull u d)) = push q (pull (u.comp k) d) := by
  rw [pull_comp]
  refine beck ?_ _
  filter_upwards [hg, sq, full] with i hi hs he
  rw [Hom.prod_at, Hom.neg_at, Hom.coprod_at]
  have comm (x) : g i (q i x) = f i (k i x) := DFunLike.congr_fun hs x
  intro p
  constructor
  · intro h
    have eq : f i p.1 = -(g i p.2) := eq_neg_of_add_eq_zero_left h
    obtain ⟨x, hx⟩ := he p.1 ⟨-p.2, by rw [eq, map_neg]⟩
    refine ⟨x, Prod.ext hx (hi ?_)⟩
    change g i (-q i x) = _
    rw [map_neg, comm, hx, eq, neg_neg]
  · rintro ⟨x, rfl⟩
    change f i (k i x) + g i (-q i x) = _
    rw [map_neg, comm, add_neg_cancel]

/-! ## Sizes -/

lemma exchange_exact {g : Hom B D} (h : ∀ᶠ i in S.U, Exact (f i) (g i))
    (b : Val C B) :
    C.size (pull f b) + C.size (push g b) =
      C.size b + C.size (pull f (⊥ : Val C B)) :=
  C.size_exact (h.mono fun _ => PairedData.exact_tr _ _ _) b

lemma size_exact {g : Hom B D} (h : ∀ᶠ i in S.U, Exact (f i) (g i)) (hf : f.Mono)
    (b : Val C B) :
    C.size (pull f b) + C.size (push g b) = C.size b :=
  C.size_right_exact hf.tr (h.mono fun _ => PairedData.exact_tr _ _ _) b

lemma room_exact {g : Hom B D} (h : ∀ᶠ i in S.U, Exact (f i) (g i)) (hg : g.Epi)
    (b : Val C B) :
    room (pull f b) + room (push g b) = room b := by
  unfold room
  rw [sub_add_sub_comm, exchange_exact h b, ← pull_top (C := C) f, ← push_top (C := C) hg,
      exchange_exact h, add_sub_add_right_eq_sub]

lemma grade_size {g : Hom B D} (h : Short f g) (b : Val C B) :
    C.size (pull f b) + C.size (push g b) = C.size b :=
  size_exact (h.mono fun _ hi => hi.2.1) (h.mono fun _ hi => hi.1) b

lemma push_exact (f : Hom A B) (a : Val C A) :
    C.size (push f a) = C.size a - C.size (pull f.kin a) := by
  rw [eq_sub_iff_add_eq, add_comm]
  refine size_exact (Eventually.of_forall fun i x => ?_)
    (Eventually.of_forall fun _ => Subtype.val_injective) a
  exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

lemma pull_exact (f : Hom A B) (b : Val C B) :
    room (pull f b) = room b - room (push f.cout b) := by
  rw [eq_sub_iff_add_eq]
  exact room_exact
    (Eventually.of_forall fun _ _ => QuotientAddGroup.eq_zero_iff _)
    (Eventually.of_forall fun _ => QuotientAddGroup.mk'_surjective _) b

lemma push_loss (f : Hom A B) (a : Val C A) :
    C.size a - C.size (push f a) ∈ Set.Icc 0 f.kernel.span := by
  rw [push_exact, sub_sub_cancel]
  exact ⟨C.size_nonneg _, size_le _⟩

lemma pull_loss (f : Hom A B) (b : Val C B) :
    room b - room (pull f b) ∈ Set.Icc 0 f.cokernel.span := by
  rw [pull_exact, sub_sub_cancel]
  exact ⟨room_nonneg _, room_le _⟩

lemma push_gap (f : Hom A B) {a a' : Val C A} (h : a ≤ a') :
    C.size (push f a') - C.size (push f a) ≤ C.size a' - C.size a := by
  rw [push_exact, push_exact, sub_sub_sub_comm]
  exact sub_le_self _ (sub_nonneg.mpr (C.size_strictMono.monotone (pull_mono _ h)))

lemma room_gap (a a' : Val C A) : room a - room a' = C.size a' - C.size a :=
  sub_sub_sub_cancel_left ..

lemma pull_gap (f : Hom A B) {b b' : Val C B} (h : b ≤ b') :
    C.size (pull f b') - C.size (pull f b) ≤ C.size b' - C.size b := by
  rw [← room_gap, pull_exact, pull_exact, sub_sub_sub_comm, room_gap, room_gap]
  exact sub_le_self _ (sub_nonneg.mpr (C.size_strictMono.monotone (push_mono _ h)))

lemma size_push (h : f.kernel.span = 0) (a : Val C A) :
    C.size (push f a) = C.size a := by
  symm
  simpa only [h, Set.Icc_self, Set.mem_singleton_iff, sub_eq_zero] using push_loss f a

lemma room_pull (h : f.cokernel.span = 0) (b : Val C B) :
    room (pull f b) = room b := by
  symm
  simpa only [h, Set.Icc_self, Set.mem_singleton_iff, sub_eq_zero] using pull_loss f b

lemma pull_push_ker (h : f.kernel.span = 0) (a : Val C A) :
    pull f (push f a) = a := by
  symm
  apply C.eq_of_size_le ((adjunction f).le_u_l a)
  rw [← size_push h, (adjunction f).l_u_l_eq_l, size_push h]

lemma push_pull_coker (h : f.cokernel.span = 0) (b : Val C B) :
    push f (pull f b) = b := by
  apply C.eq_of_size_le ((adjunction f).l_u_le b)
  rw [← sub_nonneg, ← room_gap, ← room_pull h b]
  rw [← room_pull h (push f _), (adjunction f).u_l_u_eq_u, sub_self]

lemma size_pull (h : f.Isogeny) (b : Val C B) :
    C.size (pull f b) = C.size b := by
  rw [← size_push h.1, push_pull_coker h.2]

/-! ## Columns and tests -/

lemma arr_iff_size : Arr f a b ↔ C.size (b ⊔ push f a) = C.size b := by
  rw [← push_le, ← sup_eq_left]
  exact ⟨congrArg _, fun h => (C.eq_of_size_le le_sup_left h.le).symm⟩

variable {J : Type} [Fintype J] {F : J → Band S}

lemma joint (p : ∀ j, Hom A (F j)) (a : Val C A) :
    C.size a ≤ (Hom.column p).kernel.span + ∑ j, C.size (push (p j) a) := by
  have h : push (.column p) a ≤ pile (fun j => push (p j) a) :=
    push_le.mpr (arr_column.mpr fun _ => arr_to_push ..)
  refine (sub_le_iff_le_add.mp (push_loss (.column p) a).2).trans ?_
  exact add_le_add le_rfl ((C.size_strictMono.monotone h).trans_eq (C.size_packPi _))

lemma joint_zero (p : ∀ j, Hom A (F j)) (hp : (Hom.column p).kernel.span = 0) (a : Val C A) :
    C.size a ≤ ∑ j, C.size (push (p j) a) := by
  simpa only [hp, zero_add] using joint p a

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows
