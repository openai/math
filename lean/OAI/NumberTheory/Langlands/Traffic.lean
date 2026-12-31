module

public import OAI.NumberTheory.Langlands.SparseDefs

/-!
# Cell incidence estimates

See SparseDefs for terminology.
-/

@[expose] public section
noncomputable section

open OAI.Combinatorics.Langlands

namespace OAI.NumberTheory.Langlands.Reading

variable {Ω Ω' : Type} (r s t : Reading Ω)

theorem hidden_nonneg : 0 ≤ r.hidden := log_nat_nonneg _

theorem traffic_nonneg : 0 ≤ r.traffic s := log_nat_nonneg _

theorem toll_comm : r.toll s = s.toll r := add_comm ..

theorem toll_nonneg : 0 ≤ r.toll s := add_nonneg (traffic_nonneg ..) (traffic_nonneg ..)

theorem traffic_le_toll : r.traffic s ≤ r.toll s :=
  le_add_of_nonneg_right (traffic_nonneg ..)

theorem meets_nonempty (x) : (r.meets s x).Nonempty :=
  ⟨_, x, Partn.refl .., rfl⟩

/-- Saturate a cell by meeting cells. -/
def reach (r s : Reading Ω) (x : Ω) : Set Ω :=
  {z | ∃ y, r.part.same x y ∧ s.part.same y z}

theorem reach_eq (x) : r.reach s x = s.part.label ⁻¹' r.meets s x := by
  ext; simp [reach, meets]

theorem cell_subset_reach (x) : r.part.cell x ⊆ r.reach s x :=
  fun z h => ⟨z, h, Partn.refl ..⟩

theorem reach_nonempty (x) : (r.reach s x).Nonempty :=
  ⟨x, cell_subset_reach r s x (Partn.refl ..)⟩

variable [Finite Ω]

theorem logSize_cell (x) : logSize (r.part.cell x) = r.hidden := by
  rw [logSize, r.balanced.cell_eq]; rfl

theorem ncard_label_preimage (U : Set r.part.Label) :
    (r.part.label ⁻¹' U).ncard = U.ncard * r.part.size := by
  have h : r.part.label ⁻¹' U = r.split ⁻¹' (U ×ˢ Set.univ) := by ext; simp
  rw [h, ← r.split.injective.injOn.ncard_image, Set.image_preimage_eq _ r.split.surjective,
    Set.ncard_prod, Set.ncard_univ, Nat.card_fin]

theorem ncard_reach (x) :
    (r.reach s x).ncard = (r.meets s x).ncard * s.part.size := by
  rw [reach_eq, ncard_label_preimage]

theorem logSize_reach (x) :
    logSize (r.reach s x) = logSize (r.meets s x) + s.hidden := by
  have : Nonempty Ω := ⟨x⟩
  rw [logSize, ncard_reach]
  exact log_nat_mul ((Set.ncard_pos (Set.toFinite _)).mpr (meets_nonempty ..)) s.balanced.size_pos

theorem ncard_meets_le (x) : (r.meets s x).ncard ≤ r.degree s :=
  le_ciSup (Set.finite_range (fun x => (r.meets s x).ncard) |>.bddAbove) x

theorem logSize_meets_le (x) : logSize (r.meets s x) ≤ r.traffic s :=
  log_nat_mono (ncard_meets_le ..)

theorem logSize_reach_le (x) : logSize (r.reach s x) ≤ r.traffic s + s.hidden := by
  rw [logSize_reach]; exact add_le_add (logSize_meets_le ..) le_rfl

variable [Nonempty Ω]

theorem mass_add_hidden : r.part.mass + r.hidden = Real.log (Nat.card Ω) := by
  rw [Partn.mass, hidden, ← log_nat_mul r.part.count_pos r.balanced.size_pos,
    r.balanced.count_mul_size]

theorem hidden_antitone : Antitone (hidden (Ω := Ω)) := by
  intro r s h
  have : r.part.mass ≤ s.part.mass := Partn.mass_mono h
  linarith only [this, r.mass_add_hidden, s.mass_add_hidden]

@[simp] theorem hidden_top : (⊤ : Reading Ω).hidden = 0 := by
  rw [← logSize_cell _ Classical.ofNonempty]; simp

theorem hidden_bot : (⊥ : Reading Ω).hidden = Real.log (Nat.card Ω) := by
  rw [← logSize_cell _ Classical.ofNonempty]; simp [logSize_univ]

theorem exists_degree : ∃ x, r.degree s = (r.meets s x).ncard := by
  obtain ⟨x, h⟩ := Finite.exists_max (fun x => (r.meets s x).ncard)
  exact ⟨x, le_antisymm (ciSup_le h) (ncard_meets_le ..)⟩

theorem degree_pos : 0 < r.degree s := by
  obtain ⟨x, h⟩ := exists_degree r s
  rw [h]; exact (Set.ncard_pos (Set.toFinite _)).mpr (meets_nonempty ..)

theorem degree_le_count : r.degree s ≤ s.part.count := by
  obtain ⟨x, h⟩ := exists_degree r s
  rw [h, Partn.count, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _)

theorem traffic_le_mass : r.traffic s ≤ s.part.mass := log_nat_mono (degree_le_count ..)

theorem exists_traffic : ∃ x, r.traffic s = logSize (r.meets s x) := by
  obtain ⟨x, h⟩ := exists_degree r s
  exact ⟨x, by rw [traffic, h]; rfl⟩

theorem traffic_le_iff {c : ℝ} :
    r.traffic s ≤ c ↔ ∀ x, logSize (r.meets s x) ≤ c := by
  refine ⟨fun h x => (logSize_meets_le ..).trans h, fun h => ?_⟩
  obtain ⟨x, hx⟩ := exists_traffic r s
  rw [hx]; exact h _

theorem traffic_le_iff_reach {c : ℝ} :
    r.traffic s ≤ c ↔ ∀ x, logSize (r.reach s x) ≤ c + s.hidden := by
  simp [logSize_reach, traffic_le_iff]

theorem hidden_sub_le_traffic : r.hidden - s.hidden ≤ r.traffic s := by
  let x : Ω := Classical.ofNonempty
  rw [sub_le_iff_le_add, ← r.logSize_cell x]
  exact (logSize_mono (cell_subset_reach ..)).trans (logSize_reach_le ..)

theorem traffic_of_le {r s : Reading Ω} (h : r ≤ s) :
    r.traffic s = r.hidden - s.hidden := by
  refine le_antisymm ((traffic_le_iff_reach ..).mpr fun x => ?_) (hidden_sub_le_traffic ..)
  rw [sub_add_cancel, ← r.logSize_cell x]
  refine logSize_mono ?_
  rintro z ⟨_, h₁, h₂⟩
  exact h₁.trans (h₂.mono h)

theorem traffic_eq_zero_of_le {r s : Reading Ω} (h : s ≤ r) :
    r.traffic s = 0 := by
  refine le_antisymm ((traffic_le_iff_reach ..).mpr fun x => ?_) (traffic_nonneg ..)
  rw [zero_add, ← s.logSize_cell x]
  refine logSize_mono ?_
  rintro z ⟨_, h₁, h₂⟩
  exact (h₁.mono h).trans h₂

@[simp] theorem traffic_self : r.traffic r = 0 := traffic_eq_zero_of_le le_rfl

@[simp] theorem toll_self : r.toll r = 0 := by simp [toll]

theorem traffic_eq_zero : r.traffic s = 0 ↔ s ≤ r := by
  refine ⟨fun h x y hxy => ?_, traffic_eq_zero_of_le⟩
  have hd : r.degree s = 1 := by
    have hp := degree_pos r s
    have he : (r.degree s : ℝ) = 1 := by
      rw [← Real.exp_log (by positivity : 0 < (r.degree s : ℝ)), ← traffic, h, Real.exp_zero]
    exact_mod_cast he
  have hs : (r.meets s x).Subsingleton :=
    Set.ncard_le_one_iff_subsingleton.mp
      ((ncard_meets_le ..).trans hd.le)
  exact Partn.label_eq.mp (hs ⟨x, Partn.refl .., rfl⟩ ⟨y, hxy, rfl⟩)

theorem toll_eq_zero : r.toll s = 0 ↔ r = s := by
  rw [toll, add_eq_zero_iff_of_nonneg (traffic_nonneg ..) (traffic_nonneg ..),
    traffic_eq_zero, traffic_eq_zero, and_comm, le_antisymm_iff]

theorem traffic_triangle : r.traffic t ≤ r.traffic s + s.traffic t := by
  refine (traffic_le_iff ..).mpr fun x => ?_
  choose rep hrep using s.part.label_surjective
  have hs : r.meets t x ⊆ ⋃ i ∈ r.meets s x, s.meets t (rep i) := by
    rintro _ ⟨y, h, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨s.part.label y, ⟨y, h, rfl⟩, y, ?_, rfl⟩
    exact Partn.label_eq.mp (hrep _)
  exact (logSize_mono hs).trans
    ((logSize_biUnion_le (meets_nonempty ..) _ _ (fun _ _ => logSize_meets_le ..)).trans
      (add_le_add (logSize_meets_le ..) le_rfl))

theorem toll_triangle : r.toll t ≤ r.toll s + s.toll t := by
  unfold toll; linarith only [traffic_triangle r s t, traffic_triangle t s r]

variable [Finite Ω'] [Nonempty Ω']

theorem hidden_comap (e : Ω' ≃ Ω) : (r.comap e).hidden = r.hidden := by
  have h := (r.comap e).mass_add_hidden
  rw [Nat.card_congr e, ← r.mass_add_hidden, part_comap, Partn.mass,
    Partn.count_comap e.surjective] at h
  exact add_left_cancel h

omit [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] in
theorem reach_comap (e : Ω' ≃ Ω) (x) :
    (r.comap e).reach (s.comap e) x = e ⁻¹' r.reach s (e x) := by
  ext
  simp [reach, e.surjective.exists]

theorem traffic_comap (e : Ω' ≃ Ω) :
    (r.comap e).traffic (s.comap e) = r.traffic s := by
  refine eq_of_forall_ge_iff fun c => ?_
  rw [traffic_le_iff_reach, traffic_le_iff_reach]
  have h (U : Set Ω) : logSize (e ⁻¹' U) = logSize U := by
    rw [← logSize_image e.injective.injOn, Set.image_preimage_eq _ e.surjective]
  simp only [reach_comap, hidden_comap, h]
  rw [e.surjective.forall]

theorem toll_comap (e : Ω' ≃ Ω) :
    (r.comap e).toll (s.comap e) = r.toll s := by simp [toll, traffic_comap]

theorem hidden_prod (r' : Reading Ω') :
    (r.prod r').hidden = r.hidden + r'.hidden := by
  let x : Ω := Classical.ofNonempty
  let y : Ω' := Classical.ofNonempty
  rw [← logSize_cell _ (x, y), ← r.logSize_cell x, ← r'.logSize_cell y,
    part_prod, Partn.cell_prod]
  exact logSize_prod ⟨x, Partn.refl ..⟩ ⟨y, Partn.refl ..⟩

omit [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] in
theorem reach_prod (r' s' : Reading Ω') (x) :
    (r.prod r').reach (s.prod s') x = r.reach s x.1 ×ˢ r'.reach s' x.2 := by
  ext
  simp [reach]
  grind

theorem logSize_meets_prod (r' s' : Reading Ω') (x) :
    logSize ((r.prod r').meets (s.prod s') x)
      = logSize (r.meets s x.1) + logSize (r'.meets s' x.2) := by
  have h := logSize_reach (r.prod r') (s.prod s') x
  rw [reach_prod, logSize_prod (reach_nonempty ..) (reach_nonempty ..),
    logSize_reach, logSize_reach, hidden_prod] at h
  linarith only [h]

theorem traffic_prod (r' s' : Reading Ω') :
    (r.prod r').traffic (s.prod s') = r.traffic s + r'.traffic s' := by
  apply le_antisymm
  · rw [traffic_le_iff]; intro x
    rw [logSize_meets_prod]
    exact add_le_add (logSize_meets_le ..) (logSize_meets_le ..)
  · obtain ⟨x, hx⟩ := exists_traffic r s
    obtain ⟨y, hy⟩ := exists_traffic r' s'
    rw [hx, hy, ← logSize_meets_prod r s r' s' (x, y)]
    exact logSize_meets_le ..

theorem toll_prod (r' s' : Reading Ω') :
    (r.prod r').toll (s.prod s') = r.toll s + r'.toll s' := by
  simp only [toll, traffic_prod]
  ring

end OAI.NumberTheory.Langlands.Reading

namespace OAI.NumberTheory.Langlands.Book

variable {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
    {X : Type*} [Dist X] [Zero X]

theorem Sparse.relabel {B : Book Ω X} (h : B.Sparse) (e : Ω ≃ Ω') :
    (B.relabel e).Sparse := by
  intro r s
  simpa only [Reading.point_comap, Reading.toll_comap] using! h (r.comap e) (s.comap e)

theorem Sparse.left {B : Book (Ω × Ω') X} (h : B.Sparse) : B.left.Sparse := by
  intro r s
  simpa only [Reading.point_prod, Reading.toll_prod, Reading.toll_self, add_zero, Reading.point_bot]
    using! h (r.prod ⊥) (s.prod ⊥)

theorem Sparse.right {B : Book (Ω × Ω') X} (h : B.Sparse) : B.right.Sparse := by
  intro r s
  let z : Reading Ω := ⊥
  simpa only [z, Reading.point_prod, Reading.toll_prod, Reading.toll_self, zero_add, Reading.point_bot]
    using! h (z.prod r) (z.prod s)

theorem pow_clog_bound {n : ℕ} (hn : 1 < n) : 2 ^ Nat.clog 2 n ≤ n * 2 := by
  have h₂ : 1 < 2 := by decide
  rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos h₂ hn), pow_succ]
  exact Nat.mul_le_mul_right 2 (Nat.pow_pred_clog_lt_self h₂ hn).le

theorem card_pad_le : Nat.card (Pad Ω) ≤ 8 * Nat.card Ω ^ 3 := by
  have h : 0 < Nat.card Ω := Nat.card_pos
  have hs : 0 < Nat.card Ω ^ 2 := by positivity
  rw [Pad, Nat.card_prod, Nat.card_fin, padDepth]
  refine (Nat.mul_le_mul_left _ (pow_clog_bound (by omega))).trans ?_
  exact (by ring : Nat.card Ω * (4 * Nat.card Ω ^ 2 * 2) = _).le

theorem log_card_pad_le :
    Real.log (Nat.card (Pad Ω)) ≤ 3 * (1 + Real.log (Nat.card Ω)) := by
  have h : 0 < Nat.card Ω := Nat.card_pos
  refine (log_nat_mono card_pad_le).trans ?_
  rw [log_nat_mul (by decide) (by positivity), Nat.cast_pow, Real.log_pow,
    show ((8 : ℕ) : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  norm_num; linarith

end OAI.NumberTheory.Langlands.Book
