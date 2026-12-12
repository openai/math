module

public import OAI.NumberTheory.Transcendence.Entropic.P.Defs

/-!
# Copying, gluing, and fiber entropy

Auxiliary law/entropy lemmas used by the filling argument.

* `glue` two laws conditionally independently over observations with the
  same distribution.
* `copies` conditionally independent copies over the common value of
  one observation. `MI_copies_others` bounds the information leakage
  of one copy against data from the others.
* `sum_CE_le` a chain-rule inequality.
* `CE_le_freq` conditional entropy bound with savings on an event.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Law

variable {Ω A B C D : Type*}

section Glue

variable {Ω' : Type*} (μ : Law Ω) (ν : Law Ω') (X : Ω → A) (Y : Ω' → A)

/-- Joint law intended for use when the laws of X and Y match. -/
def glue : Law (Ω × Ω') := μ.addVar ((ν.cond Y) ∘ X)

theorem map_fst_glue : (μ.glue ν X Y).map Prod.fst = μ :=
  map_fst_addVar ..

variable {μ ν X Y}

theorem map_snd_glue (h : μ.map X = ν.map Y) :
    (μ.glue ν X Y).map Prod.snd = ν := by
  rw [glue, map_snd_addVar]
  calc
    _ = (μ.map X).bind (ν.cond Y) := ext_avg fun _ => by simp
    _ = _ := by rw [h, bind_cond]

theorem mem_glue (h : μ.map X = ν.map Y) {s : Ω × Ω'} :
    s ∈ (μ.glue ν X Y).supp ↔ s.1 ∈ μ.supp ∧ s.2 ∈ ν.supp ∧ Y s.2 = X s.1 := by
  rw [glue, mem_supp_addVar]
  exact and_congr_right fun hs => mem_supp_cond (by rw [← h]; exact mem_map μ X hs)

theorem CE_glue (h : μ.map X = ν.map Y) (f : Ω' → B) :
    (μ.glue ν X Y).CE (f ∘ Prod.snd) Prod.fst = ν.CE f Y := by
  rw [glue, CE_addVar, CE_eq_avg, ← h, avg_map]
  rfl

theorem MI_glue (h : μ.map X = ν.map Y) (f : Ω' → B) :
    (μ.glue ν X Y).MI Prod.fst (f ∘ Prod.snd) = ν.MI Y f := by
  rw [MI_comm, MI_eq, ← H_map, map_snd_glue h, CE_glue h,
    ← MI_eq, MI_comm]

theorem avg_glue (t : Ω × Ω' → ℝ) :
    (μ.glue ν X Y).avg t = (μ.map X).avg
      (fun a => ((μ.cond X a).prod (ν.cond Y a)).avg t) := by
  rw [glue, avg_addVar]
  simp only [avg_prod]
  exact (μ.disintegrate X (fun a x => (ν.cond Y a).avg fun y => t (x,y))).symm

theorem glue_swap (h : μ.map X = ν.map Y) :
    (μ.glue ν X Y).map Prod.swap = ν.glue μ Y X := by
  refine ext_avg fun f => ?_
  rw [avg_map, avg_glue, avg_glue, h]
  refine avg_congr fun a _ => ?_
  rw [avg_prod, avg_prod]
  exact avg_comm _ _ (fun x y => f (y,x))

/-- The right sample is conditionally independent of the left over X.
This form covers in particular leakage of f to the right sample. -/
theorem MI_glue_left (h : μ.map X = ν.map Y) (f : Ω → B) :
    (μ.glue ν X Y).MI (f ∘ Prod.fst) Prod.snd = μ.MI f X := by
  -- via symmetry
  rw [MI_comm, μ.MI_comm]
  simpa only [← glue_swap h, MI_map] using! MI_glue h.symm f

end Glue

section Copies

variable (μ : Law Ω) (X : Ω → A) (ι : Type*) [Fintype ι]

/-- Law of X and conditionally independent copies given X. -/
def copies : Law (A × (ι → Ω)) :=
  (μ.map X).addVar fun a => pi (fun _ : ι => μ.cond X a)

theorem map_fst_copies : (μ.copies X ι).map Prod.fst = μ.map X :=
  map_fst_addVar ..

theorem mem_copies {s : A × (ι → Ω)} :
    s ∈ (μ.copies X ι).supp ↔
    s.1 ∈ (μ.map X).supp ∧ ∀ i, s.2 i ∈ μ.supp ∧ X (s.2 i) = s.1 := by
  rw [copies, mem_supp_addVar, mem_supp_pi]
  exact and_congr_right fun h => forall_congr' fun _ => mem_supp_cond h

variable {ι}

theorem map_copies (i : ι) : (μ.copies X ι).map (fun s => s.2 i) = μ := by
  refine ext_avg fun f => ?_
  rw [avg_map, copies, avg_addVar, ← disintegrate μ X (fun _ => f)]
  exact avg_congr fun a _ => (avg_map _ (fun s : ι → Ω => s i) f).symm.trans (by rw [pi_proj])

theorem CE_copies (i : ι) (f : Ω → B) :
    (μ.copies X ι).CE (fun s => f (s.2 i)) Prod.fst = μ.CE f X := by
  rw [copies, CE_addVar, CE_eq_avg]
  exact avg_congr fun a _ => (H_map _ (fun s : ι → Ω => s i) f).symm.trans (by rw [pi_proj])

theorem CE_copies_pi {T : ι → Type*} (f : ∀ i, Ω → T i) :
    (μ.copies X ι).CE (fun s i => f i (s.2 i)) Prod.fst =
    ∑ i, μ.CE (f i) X := by
  simp only [copies, CE_addVar]
  simp only [H, pi_map, ent_pi, avg_sum]
  exact Finset.sum_congr rfl (fun i _ => (μ.CE_eq_avg _ _).symm)

theorem MI_copies_pi {T : ι → Type*} (f : ∀ i, Ω → T i) :
    (μ.copies X ι).MI (fun s i => f i (s.2 i)) Prod.fst ≤
    ∑ i, μ.MI (f i) X := by
  simp only [MI_eq, CE_copies_pi, Finset.sum_sub_distrib]
  refine sub_le_sub ?_ le_rfl
  exact (H_pi_le ..).trans_eq (Finset.sum_congr rfl fun i _ =>
    (H_map (μ.copies X ι) (fun s => s.2 i) (f i)).symm.trans (by rw [map_copies]))

/-- Total correlation dominates pair-vs-others correlation. -/
theorem CMI_pi_others (i : ι) {T : ι → Type*} (f : Ω → ∀ j, T j) :
    μ.CMI (fun s => f s i) (fun s (j : {j // j ≠ i}) => f s j) X ≤
      (∑ j, μ.CE (fun s => f s j) X) - μ.CE f X := by
  classical
  rw [CMI_eq, Fintype.sum_eq_add_sum_subtype_ne _ i]
  refine sub_le_sub (add_le_add le_rfl (CE_pi_le ..)) (CE_mono ?_)
  intro s _ t _ h
  simp only [pair_apply, Prod.mk.injEq] at h
  funext j
  obtain rfl | he := eq_or_ne j i
  · exact h.1
  · exact congrFun h.2 ⟨j, he⟩

theorem CMI_copies_others (i : ι) :
    (μ.copies X ι).CMI (fun s => s.2 i)
      (fun s (j : {j // j ≠ i}) => s.2 j) Prod.fst = 0 := by
  refine le_antisymm ((CMI_pi_others (μ.copies X ι) Prod.fst i Prod.snd).trans ?_)
    (CMI_nonneg ..)
  exact sub_nonpos.mpr (le_of_eq ((Finset.sum_congr rfl fun j _ => μ.CE_copies X j id).trans
    (μ.CE_copies_pi X (fun _ : ι => id)).symm))

theorem CMI_mono_right {μ : Law Ω} {X : Ω → A} {Y : Ω → B} {Z : Ω → C}
    {W : Ω → D} (h : μ.Reads W Z) :
    μ.CMI Y Z X ≤ μ.CMI Y W X :=
  sub_le_sub le_rfl (CE_anti (.pair (.trans .fst h) .snd))

theorem MI_copies_others (i : ι) (f : Ω → B) :
    (μ.copies X ι).MI (fun s => s.2 i)
      (fun s (j : {j // j ≠ i}) => f (s.2 j)) ≤ Fintype.card ι * μ.MI f X := by
  let v := μ.copies X ι
  let here (s : A × (ι → Ω)) := s.2 i
  let others (s : A × (ι → Ω)) (j : {j // j ≠ i}) := f (s.2 j)
  let obs (s : A × (ι → Ω)) (j : ι) := f (s.2 j)
  calc
    _ ≤ v.MI (here ⊔ᵣ Prod.fst) others := MI_mono_left .fst
    _ ≤ 0 + v.MI Prod.fst obs := by
      rw [MI_pair_left]
      refine add_le_add ((CMI_mono_right ?_).trans_eq (μ.CMI_copies_others X i))
        (MI_mono_right (.of_factors (fun z j => z j) fun _ _ => rfl))
      exact .of_factors (fun z j => f (z j)) (fun _ _ => rfl)
    _ ≤ _ := by
      rw [zero_add, MI_comm]
      simpa using! μ.MI_copies_pi X (fun _ : ι => f)

end Copies

section Bounds

variable (μ : Law Ω) (X : Ω → A)

/-- Sum of fully conditional entropies is at most joint entropy.
Condition additionally on X throughout. -/
theorem sum_CE_le {ι : Type*} [Fintype ι] {T : ι → Type*} (f : Ω → ∀ i, T i) :
    ∑ i, μ.CE (fun s => f s i) ((fun s (j : {j // j ≠ i}) => f s j) ⊔ᵣ X) ≤
      μ.CE f X := by
  classical
  let part (I : Finset ι) (s : Ω) (j : I) := f s j
  suffices ∀ I : Finset ι,
      ∑ i ∈ I, μ.CE (fun s => f s i) ((fun s (j : {j // j ≠ i}) => f s j) ⊔ᵣ X) ≤
        μ.CE (part I) X from
    (this _).trans (CE_mono (.of_factors (fun z j => z j) fun _ _ => rfl))
  intro I
  induction I using Finset.induction_on with
  | empty => simpa using μ.CE_nonneg (part ∅) X
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    calc
      _ ≤ μ.CE (fun s => f s i) (part I ⊔ᵣ X) + μ.CE (part I) X := by
        refine add_le_add (CE_anti (.pair (.trans .fst ?_) .snd)) ih
        exact .of_factors (fun z j => z ⟨j, fun h => hi (h ▸ j.2)⟩) fun _ _ => rfl
      _ ≤ _ := by
        rw [← CE_pair]
        exact CE_mono (.of_factors (fun z => (z ⟨i, by simp⟩,
          fun j => z ⟨j, Finset.mem_insert_of_mem j.2⟩)) fun _ _ => rfl)

theorem avg_add_prob (P : Ω → Prop) [DecidablePred P] (a b : ℝ) :
    μ.avg (fun s => a + if P s then b else 0) = a + b * μ.prob P := by
  rw [avg_add, avg_const, prob_eq, ← avg_const_mul]
  simp

/-- Encode the bit P. On hits possible X-values have log-count smaller by g;
hence an entropy saving g times probability of the event. -/
theorem CE_le_freq (Y : Ω → B) (P : Ω → Prop) (r g : ℝ)
    (t : Finset A) (ht : t.card ≤ Real.exp r) (hall : ∀ s ∈ μ.supp, X s ∈ t)
    (hhit : ∀ s ∈ μ.supp, ∃ u : Finset A, u.card ≤ Real.exp (r - g) ∧
      ∀ z ∈ μ.supp, Y z = Y s → P z → X z ∈ u) :
    μ.CE X Y ≤ r - g * μ.prob P + 1 := by
  classical
  let Z s := decide (P s)
  refine (CE_mono (Y := X ⊔ᵣ Z) .fst).trans ?_
  rw [CE_pair]
  apply add_le_add
  · rw [sub_eq_add_neg, ← neg_mul, ← avg_add_prob]
    refine μ.CE_le_avg _ _ _ (fun s hs => ?_)
    split
    · rename_i hp
      obtain ⟨u,hu,h⟩ := hhit s hs
      refine ⟨u,hu,fun z hz e => ?_⟩
      simp only [pair_apply, Prod.mk.injEq, Z, decide_eq_decide] at e
      exact h z hz e.2 (e.1.mpr hp)
    · exact ⟨t, by simpa, fun z hz _ => hall z hz⟩
  · refine (μ.CE_le_H ..).trans (μ.H_le_of_mem Z Finset.univ ?_ (by simp))
    simpa [one_add_one_eq_two] using Real.add_one_le_exp 1

theorem CE_add_MI (Y : Ω → B) (Z : Ω → C) :
    μ.CE X Y ≤ μ.CE X (Z ⊔ᵣ Y) + μ.MI (X ⊔ᵣ Y) Z := by
  rw [MI_pair_left, CMI]
  linarith [μ.MI_nonneg Y Z]

theorem CE_add_MI_map (Y : A → B) (Z : A → C) (S : Ω → D) :
    (μ.map X).CE Y Z ≤ μ.CE (Y ∘ X) (S ⊔ᵣ (Z ∘ X)) + μ.MI X S := by
  rw [CE_map]
  exact (μ.CE_add_MI ..).trans (add_le_add le_rfl (MI_mono_left
    (.of_factors (Y ⊔ᵣ Z) fun _ _ => rfl)))

end Bounds

end OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Law
