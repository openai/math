module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympBasic

/-!
# Uniform savings and scale interpolation

Helpers for converting subpower estimates into explicit/uniform ones and for
inserting auxiliary scales. The workhorse is `underspill`: to get some positive
fixed exponent, suffices verify a statement for every growing subpower scale.

Used in particular in paper 4 for the plane equidistribution arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra

open Filter

variable {s t x y : Fam ℝ}

/-! ## Convenient criteria -/

theorem price_subpower_one (hs : Large s) :
    x ≪[subpower s] 1 ↔ ∀ δ : ℝ, 0 < δ → Ev (|x| ≤ s ^ δ) := by
  simp [price_subpower hs]

theorem price_power_one (hs : Large s) :
    x ≪[power s] 1 ↔ ∃ δ : ℝ, 0 < δ ∧ Ev (|x| ≤ s ^ δ) := by
  simp [price_power hs]

private theorem ev_mul_lt_one (hs : Large s) (δ : ℝ) :
    Ev (s ^ δ * |x| < |(1 : ℝ)|) ↔ Ev (|x| < s ^ (-δ)) := by
  apply eventually_congr
  filter_upwards [hs.gt 0] with i hi
  rw [abs_one, Real.rpow_neg hi.le, ← one_div,
    lt_div_iff₀' (Real.rpow_pos_of_pos hi _)]

theorem saving_subpower_one (hs : Large s) :
    x ≪≪[subpower s] 1 ↔ ∃ δ : ℝ, 0 < δ ∧ Ev (|x| < s ^ (-δ)) := by
  simp only [saving_subpower hs, ev_mul_lt_one hs]

theorem saving_power_one (hs : Large s) :
    x ≪≪[power s] 1 ↔ ∀ δ : ℝ, 0 < δ → Ev (|x| < s ^ (-δ)) := by
  simp only [saving_power hs, ev_mul_lt_one hs]

theorem Large.power_le_iff (hs : Large s) {C : Cut} :
    power s ≤ C ↔ s ≪[C] 1 := by
  constructor
  · intro h
    apply Price.mono _ h
    refine (price_power_one hs).mpr ⟨1, one_pos, ?_⟩
    filter_upwards [hs.ge 0] with i hi
    simp [abs_of_nonneg hi]
  · intro h
    apply hs.power_le
    simpa using (h ((hs.gt 0).mono fun _ hi => hi.ne')).2

theorem Large.gap_iff (hs : Large s) (ht : Large t) :
    Gap s t ↔ s ≪[subpower t] 1 :=
  Iff.trans ⟨Gap.le, fun h => ⟨hs, ht, h⟩⟩ hs.power_le_iff

theorem Gap.small (h : Gap s t) : s ≪[subpower t] 1 :=
  (h.left.gap_iff h.right).mp h

/-! ## Overspill with scale interpolation -/

private def mesh (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private theorem mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

private theorem mesh_small {n : Fam ℕ} (hn : Tendsto (@n) steps atTop)
    {δ : ℝ} (hδ : 0 < δ) : Ev (mesh n ≤ δ) := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  filter_upwards [hn.eventually (eventually_ge_atTop m)] with i hi
  refine le_trans ?_ hm.le
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hi) _)

/-- If a property holds at all positive powers ≤ 1 of a scale, it holds
somewhere subpower but growing. Can also make the new scale grow fast enough
that a given subpower comparison still holds. -/
theorem overspill_threshold {p : Fam (ℝ → Prop)}
    (hs : Large s) (hxy : x ≪[subpower s] y)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Ev (p (s ^ δ))) :
    ∃ t : Fam ℝ, Gap t s ∧ x ≪[subpower t] y ∧ Ev (p t) := by
  have hp (m : ℕ) : Ev (p (s ^ mesh m) ∧ (m : ℝ) ≤ s ^ mesh m ∧
      |x| ≤ (s ^ mesh m) ^ mesh m * |y|) := by
    have hδ := mesh_pos m
    have hδ' : mesh m ≤ 1 := by
      unfold mesh
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))
    filter_upwards [h _ hδ hδ', hs.ge 0, hs.ge ((m : ℝ) ^ (mesh m)⁻¹),
      (price_subpower hs).mp hxy _ (mul_pos hδ hδ)] with i hi h0 hb he
    rw [← Real.rpow_mul h0]
    exact ⟨hi, (Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) h0 hδ).mp hb, he⟩
  obtain ⟨n, hn, hp'⟩ := overspill hp
  let t : Fam ℝ := s ^ mesh n
  have ht : Large t :=
    tendsto_atTop_mono' _ (hp'.mono fun _ hi => hi.2.1)
      (tendsto_natCast_atTop_atTop.comp hn)
  refine ⟨t, (ht.gap_iff hs).mpr ((price_subpower_one hs).mpr ?_),
    (price_subpower ht).mpr ?_, hp'.mono fun _ hi => hi.1⟩
  · intro δ hδ
    filter_upwards [hs.ge 1, ht.ge 0, mesh_small hn hδ] with i hi h0 he
    rw [abs_of_nonneg h0]
    exact Real.rpow_le_rpow_of_exponent_le hi he
  · intro δ hδ
    filter_upwards [ht.ge 1, hp', mesh_small hn hδ] with i hi hp he
    exact hp.2.2.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hi he) (abs_nonneg _))

theorem interpolate (hs : Large s) (hxy : x ≪[subpower s] y) :
    ∃ t : Fam ℝ, Gap t s ∧ x ≪[subpower t] y := by
  obtain ⟨t, hg, h, _⟩ := overspill_threshold (p := fun _ => True) hs hxy
    (fun _ _ _ => always trivial)
  exact ⟨t, hg, h⟩

theorem Gap.interpolate (h : Gap s t) : ∃ r : Fam ℝ, Gap s r ∧ Gap r t := by
  obtain ⟨r, hg, h'⟩ := Ultra.interpolate h.right h.small
  exact ⟨r, (h.left.gap_iff hg.left).mpr h', hg⟩

theorem overspill_gap {p : Fam (ℝ → Prop)} (hs : Large s)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Ev (p (s ^ δ))) :
    ∃ t : Fam ℝ, Gap t s ∧ Ev (p t) := by
  obtain ⟨t, hg, _, hp⟩ := overspill_threshold hs (Price.refl 1) h
  exact ⟨t, hg, hp⟩

/-- If a property holds at every growing subpower scale, it holds somewhere at
a fixed power. -/
theorem underspill {p : Fam (ℝ → Prop)} (hs : Large s)
    (h : ∀ t : Fam ℝ, Gap t s → Ev (p t)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Ev (p (s ^ δ)) := by
  by_contra! hn
  obtain ⟨t, hg, hp⟩ := overspill_gap (p := fun r => ¬ p r) hs hn
  exact ev_not.mp hp (h t hg)

/-- A saving beats any loss within the same cut. -/
theorem Saving.beats {C : Cut} (h : x ≪≪[C] y) {z : Fam ℝ}
    (hz : z ≪[C] 1) : Ev (|z| * |x| < |y|) := by
  obtain ⟨e, he, hz⟩ := price_iff_exp.mp hz
  simp only [abs_one, mul_one] at hz
  filter_upwards [hz, saving_iff_exp.mp h e he] with i hi he
  exact (mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans_lt he

theorem uniform_saving_subpower {α : Type*} (hs : Large s)
    {good : Fam (α → Prop)} {f g : Fam (α → ℝ)}
    (h : ∀ a : Fam α, Ev (good a) → f a ≪≪[subpower s] g a) :
    ∃ δ : ℝ, 0 < δ ∧ Ev (∀ a, good a → s ^ δ * |f a| < |g a|) := by
  have hr (t : Fam ℝ) (ht : Gap t s) : Ev (∀ a, good a → t * |f a| < |g a|) := by
    refine ev_forall.mpr fun a => ev_imp.mpr fun ha => ?_
    filter_upwards [ht.left.ge 0, (h a ha).beats ht.small] with i hi he
    rwa [abs_of_nonneg hi] at he
  obtain ⟨δ, hδ, _, h⟩ := underspill (p := fun t => ∀ a, good a → t * |f a| < |g a|) hs hr
  exact ⟨δ, hδ, h⟩

theorem uniform_saving_subpower_one {α : Type*} (hs : Large s)
    {good : Fam (α → Prop)} {f : Fam (α → ℝ)}
    (h : ∀ a : Fam α, Ev (good a) → f a ≪≪[subpower s] 1) :
    ∃ δ : ℝ, 0 < δ ∧ Ev (∀ a, good a → |f a| < s ^ (-δ)) := by
  obtain ⟨δ, hδ, he⟩ := uniform_saving_subpower (g := fun _ => 1) hs h
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hs.gt 0, he] with i hi he a ha
  rw [Real.rpow_neg hi.le, ← one_div, lt_div_iff₀' (Real.rpow_pos_of_pos hi _)]
  simpa using he a ha

/-! ## Passing back to ordinary filters -/

variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {S : α → ℝ}

/-- As in `underspill` but deducing an assertion in a general countably
generated filter. We assume verification for all sequences tending to the
filter (along our ultrafilter) and all growing subpower scales. -/
theorem eventually_underspill (hS : Tendsto S l atTop)
    {p : α → ℝ → Prop}
    (h : ∀ u : Fam α, Tendsto (@u) steps l →
      ∀ t : Fam ℝ, Gap t (S u) → Ev (p u t)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ a in l, p a (S a ^ δ) := by
  by_contra! hn
  have hf (m : ℕ) : ∃ᶠ a in l, ¬ p a (S a ^ mesh m) ∧
      (m : ℝ) ≤ S a ^ mesh m := by
    have hδ' : mesh m ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))
    apply (hn _ (mesh_pos m) hδ').and_eventually
    filter_upwards [hS.eventually (eventually_ge_atTop 0),
      hS.eventually (eventually_ge_atTop ((m : ℝ) ^ (mesh m)⁻¹))] with a h0 hb
    exact (Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) h0 (mesh_pos m)).mp hb
  obtain ⟨v, hv, hb⟩ := exists_seq_forall_of_frequently
    ((Eventually.of_forall (f := atTop) hf).frequently.uncurry)
  let u : Fam α := (v Step.index).2
  let n : Fam ℕ := (v Step.index).1
  let t : Fam ℝ := S u ^ mesh n
  have hu : Tendsto (@u) steps l := hv.snd.comp tendsto_index
  have hn : Tendsto (@n) steps atTop := hv.fst.comp tendsto_index
  have hs : Large (S u) := hS.comp hu
  have ht : Large t :=
    tendsto_atTop_mono (fun _ => (hb _).2) (tendsto_natCast_atTop_atTop.comp hn)
  have hg : Gap t (S u) := by
    refine (ht.gap_iff hs).mpr ((price_subpower_one hs).mpr fun δ hδ => ?_)
    filter_upwards [hs.ge 1, ht.ge 0, mesh_small hn hδ] with i hi h0 he
    rw [abs_of_nonneg h0]
    exact Real.rpow_le_rpow_of_exponent_le hi he
  exact ev_not.mp (always (hb _).1) (h u hu t hg)

/-- A sequence-wise saving gives a power saving, uniformly in auxiliary
parameters. -/
theorem eventually_power_saving {β : Type*} {good : α → β → Prop} {f : α → β → ℝ}
    (hS : Tendsto S l atTop)
    (h : ∀ u : Fam α, Tendsto (@u) steps l →
      ∀ a : Fam β, Ev (good u a) → f u a ≪≪[subpower (S u)] 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ v in l, ∀ a, good v a → |f v a| < S v ^ (-δ) := by
  let p v t := ∀ a, good v a → |f v a| < (t : ℝ)⁻¹
  have hp (u : Fam α) (hu : Tendsto (@u) steps l)
      (t : Fam ℝ) (ht : Gap t (S u)) : Ev (p u t) := by
    refine ev_forall.mpr fun a => ev_imp.mpr fun ha => ?_
    filter_upwards [ht.left.gt 0, (h u hu a ha).beats ht.small] with i hi he
    rw [← one_div, lt_div_iff₀' hi]
    simpa [abs_of_pos hi] using he
  obtain ⟨δ, hδ, _, he⟩ := eventually_underspill hS hp
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hS.eventually (eventually_ge_atTop 0), he] with v hv he a ha
  rw [Real.rpow_neg hv]
  exact he a ha

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra
