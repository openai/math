module

public import OAI.NumberTheory.ShaFiniteness.Tape.Recovery

/-!
# Vertical finite-height lattice

A grade identity for defects at finite width, used here to prove closure of the finite
height lattice, later in the grade inequality for modified degrees.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology
open scoped Proof

variable {D : Script} {S : Square D} (t : Tape S)

def deficit (T : t.Cut → S.Sections) (X) (w) := w * len X - len (T X w)

abbrev defect := t.deficit t.sat

theorem bound_iff (X r) :
    t.Small X ∧ t.ht X ≤ r ↔ ∀ w, t.defect X w ≤ r :=
  ⟨fun h w => (h.1.defect_le w).trans h.2,
   fun h => ⟨⟨r,fun w => by have := h w; unfold defect deficit at this; linarith⟩,ciSup_le h⟩⟩

theorem cheap_of_defect {X} (h : ∀ w, t.defect X w ≤ 0) : t.Cheap X := by
  obtain ⟨m,k⟩ := (t.bound_iff ..).mpr h
  exact ⟨m,k.antisymm m.ht_nonneg⟩

/-- Grade identity at finite width. -/
theorem grade_deficit (T : t.Cut → S.Sections) (f : D.R) (X Y : t.Cut) (w c : ℝ)
    (hk : T (X ⊓ (t.act f).comap Y) w =
      T X w ⊓ (S.send f w (w+c)).comap (T Y (w+c)))
    (hi : (S.send f w (w+c)).map (T X w) ⊔ T Y (w+c) ≤ T ((t.act f).map X ⊔ Y) (w+c)) :
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    t.deficit T K w + t.deficit T I (w+c) +
      gap (T I (w+c)) ((S.send f w (w+c)).map (T X w) ⊔ T Y (w+c)) =
      t.deficit T X w + t.deficit T Y (w+c) + c * (len I - len Y) := by
  have e := (t.act f).gap_map X Y
  have k := (S.send f w (w+c)).gap_map (T X w) (T Y (w+c))
  rw [gap_eq_sup,gap_eq] at e k
  dsimp only [deficit]
  rw [hk,gap_eq,inf_eq_right.mpr hi]
  linear_combination w * e - k

variable [t.Register] {X Y : t.Cut} {f : D.R}

theorem defect_mono (X) : Monotone (t.defect X) := by
  intro a b h
  unfold defect deficit
  linarith [t.len_sat_increment h X]

theorem defect_nonneg (X) {w} (h : 0 ≤ w) : 0 ≤ t.defect X w :=
  sub_nonneg.mpr (t.len_sat_le X h)

theorem tendsto_defect (h : t.Small X) : Tendsto (t.defect X) atTop (𝓝 (t.ht X)) :=
  tendsto_atTop_ciSup (t.defect_mono X) ⟨_,Set.forall_mem_range.mpr h.defect_le⟩

theorem bound_eventually {r} (h : ∀ᶠ w in atTop, t.defect X w ≤ r) :
    t.Small X ∧ t.ht X ≤ r := by
  refine (t.bound_iff ..).mpr fun w => ?_
  obtain ⟨v,hv,h⟩ := ((eventually_ge_atTop w).and h).exists
  exact (t.defect_mono X hv).trans h

theorem small_eventually {r} (h : ∀ᶠ w in atTop, t.defect X w ≤ r) : t.Small X :=
  (t.bound_eventually h).1

theorem cheap_eventually (h : ∀ᶠ w in atTop, t.defect X w ≤ 0) : t.Cheap X :=
  t.cheap_of_defect ((t.bound_iff ..).mp (t.bound_eventually h))

theorem cheap_top' : t.Cheap ⊤ := by
  apply t.cheap_eventually
  filter_upwards [eventually_ge_atTop 0] with w hw
  rw [defect,deficit,t.len_top,t.sat_top,Pi.top_apply,mul_one]
  exact sub_nonpos.mpr (S.V_vol_eq hw).ge

omit [t.Register] in
theorem cheap_bot' : t.Cheap ⊥ := by
  refine t.cheap_of_defect fun w => ?_
  simp only [defect,deficit,Cut.len_bot,mul_zero,sub_nonpos]
  exact Cut.len_nonneg _

/-- Finite-width bound including loss. -/
theorem grade_bound (hf : f.Good D.n) (h : t.Small X) (k : t.Small Y) (w) :
    let c := f.cost D.n
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    t.defect K w + t.defect I (w+c) +
      gap (t.sat I (w+c)) ((S.send f w (w+c)).map (t.sat X w) ⊔ t.sat Y (w+c))
      ≤ t.ht X + t.ht Y + c := by
  dsimp only [defect]
  rw [t.grade_deficit _ _ _ _ _ _ (by rw [t.sat_inf,Pi.inf_apply,t.sat_act hf le_rfl])
    (sup_le (t.map_sat_le hf le_rfl le_sup_left) (t.sat_mono le_sup_right _))]
  refine add_le_add (add_le_add (h.defect_le _) (k.defect_le _)) ?_
  exact mul_le_of_le_one_right hf.cost_nonneg
    ((sub_le_self _ (Cut.len_nonneg _)).trans (t.len_le_one _))

theorem grade_parts (hf : f.Good D.n) (h : t.Small X) (k : t.Small Y) {w} (hw : 0 ≤ w) :
    let c := f.cost D.n
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    let r := t.ht X + t.ht Y + c
    t.defect K w ≤ r ∧ t.defect I w ≤ r ∧
      gap (t.sat I (w+c)) ((S.send f w (w+c)).map (t.sat X w) ⊔ t.sat Y (w+c)) ≤ r := by
  intro c K I r
  have g := t.grade_bound hf h k w
  have hw' : w ≤ w + c := le_add_of_nonneg_right hf.cost_nonneg
  have hK := t.defect_nonneg K hw
  have hI := t.defect_nonneg I (hw.trans hw')
  exact ⟨((le_add_of_nonneg_right hI).trans (le_add_of_nonneg_right (gap_nonneg ..))).trans g,
    (t.defect_mono I hw').trans
      (((le_add_of_nonneg_left hK).trans (le_add_of_nonneg_right (gap_nonneg ..))).trans g),
    (le_add_of_nonneg_left (add_nonneg hK hI)).trans g⟩

theorem small_grade (hf : f.Good D.n) (h : t.Small X) (k : t.Small Y) :
    t.Small (X ⊓ (t.act f).comap Y) ∧ t.Small ((t.act f).map X ⊔ Y) :=
  ⟨t.small_eventually ((eventually_ge_atTop 0).mono fun _ hw => (t.grade_parts hf h k hw).1),
   t.small_eventually ((eventually_ge_atTop 0).mono fun _ hw => (t.grade_parts hf h k hw).2.1)⟩

theorem small_map' (hf : f.Good D.n) (h : t.Small X) : t.Small ((t.act f).map X) := by
  simpa using (t.small_grade hf h t.cheap_bot'.small).2

theorem small_comap' (hf : f.Good D.n) (h : t.Small X) : t.Small ((t.act f).comap X) := by
  simpa using (t.small_grade hf t.cheap_top'.small h).1

theorem small_sup' (h : t.Small X) (k : t.Small Y) : t.Small (X ⊔ Y) := by
  simpa [t.act_one] using (t.small_grade Op.good_one h k).2

theorem small_inf' (h : t.Small X) (k : t.Small Y) : t.Small (X ⊓ Y) := by
  simpa [t.act_one] using (t.small_grade Op.good_one h k).1

theorem cheap_sup' (h : t.Cheap X) (k : t.Cheap Y) : t.Cheap (X ⊔ Y) := by
  apply t.cheap_eventually
  filter_upwards [eventually_ge_atTop 0] with w hw
  simpa [t.act_one,h.ht,k.ht] using (t.grade_parts Op.good_one h.small k.small hw).2.1

theorem sat_sup_cheap (h : t.Cheap X) (k : t.Cheap Y) :
    t.sat (X ⊔ Y) = t.sat X ⊔ t.sat Y := by
  funext w
  rcases le_total w 0 with hw|hw
  · exact (S.bot_V hw _).trans (S.bot_V hw _).symm
  have g := (t.grade_parts Op.good_one h.small k.small hw).2.2
  rw [t.act_one, Op.cost_one, add_zero, S.send_one_self] at g
  simp only [Hom.one_map,h.ht,k.ht,add_zero] at g
  refine le_antisymm (gap_eq_zero.mp (le_antisymm g (gap_nonneg ..)))
    (sup_le (t.sat_mono le_sup_left _) (t.sat_mono le_sup_right _))

end OAI.NumberTheory.ShaFiniteness.Tape
