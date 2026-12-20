module

public import OAI.NumberTheory.ShaFiniteness.Flags.Levels

/-!
# Rounding error and approximating flags on finite grids
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Levels
open OAI.NumberTheory.HeckeWeil.AR Set Filter Topology

variable (g : Levels)

/-- Maximum gap, or zero in the singleton case. -/
def mesh : ℝ := sSup (insert 0 (range g.jump))

lemma mesh_nonneg : 0 ≤ g.mesh :=
  le_csSup ((finite_range g.jump).insert 0).bddAbove (mem_insert _ _)

lemma jump_le (i) : g.jump i ≤ g.mesh :=
  le_csSup ((finite_range g.jump).insert 0).bddAbove (Or.inr (mem_range_self i))

lemma mesh_le {r} (hr : 0 ≤ r) (h : ∀ i, g.jump i ≤ r) : g.mesh ≤ r := by
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl|⟨i,rfl⟩)
  · exact hr
  · exact h i

/-- Arithmetic grid, with given left endpoint and step. -/
def uniform (n : ℕ) (a d : ℝ) (hd : 0 < d) : Levels where
  n := n
  val i := a + i.val * d
  strictMono := fun _ _ h => add_lt_add_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hd) a

section
variable (n : ℕ) (a d : ℝ) (hd : 0 < d)

lemma uniform_val (i) : uniform n a d hd i = a + i.val * d := rfl

@[simp] lemma uniform_lo : (uniform n a d hd).lo = a := by rw [lo, uniform_val]; simp

@[simp] lemma uniform_hi : (uniform n a d hd).hi = a + n * d := rfl

@[simp] lemma uniform_jump (i) : (uniform n a d hd).jump i = d := by
  simp only [jump, uniform_val, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

end

lemma exists_uniform {a b ε : ℝ} (h : a ≤ b) (he : 0 < ε) :
    ∃ g : Levels, g.lo = a ∧ g.hi = b ∧ g.mesh ≤ ε ∧ ∀ i, g.jump i = g.mesh := by
  rcases h.eq_or_lt with rfl|hab
  · let g := uniform 0 a ε he
    exact ⟨g, uniform_lo .., by simp [g], g.mesh_le he.le (fun _ => (uniform_jump ..).le),
      fun i => Fin.elim0 i⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/ε)
  have ha : 0 < b-a := sub_pos.mpr hab
  have hn' : (0 : ℝ) < n := (div_pos ha he).trans hn
  let d := (b-a)/n
  have hd : 0 < d := div_pos ha hn'
  let g := uniform n a d hd
  have hm : g.mesh ≤ d := g.mesh_le hd.le fun _ => (uniform_jump ..).le
  have hme : d < ε := (div_lt_iff₀ hn').mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hn)
  refine ⟨g, uniform_lo .., ?_, hm.trans hme.le, fun i =>
    le_antisymm (g.jump_le i) (hm.trans (uniform_jump ..).ge)⟩
  change a + (n : ℝ) * ((b-a)/n) = b
  field_simp
  ring

lemma exists_fine {a b ε : ℝ} (h : a ≤ b) (he : 0 < ε) :
    ∃ g : Levels, g.lo = a ∧ g.hi = b ∧ g.mesh ≤ ε := by
  obtain ⟨g,ga,gb,hg,_⟩ := exists_uniform h he
  exact ⟨g,ga,gb,hg⟩

lemma exists_approx (n : ℕ) :
    ∃ g : Levels, g.lo = -n ∧ g.hi = n ∧ g.mesh ≤ 1 / (n + 1 : ℝ) :=
  exists_fine ((neg_nonpos.mpr (by positivity)).trans (by positivity)) (by positivity)

/-- A sequence of grids approximating all flags by rounding. -/
def approx (n : ℕ) : Levels := (exists_approx n).choose

@[simp] lemma approx_lo (n : ℕ) : (approx n).lo = -n := (exists_approx n).choose_spec.1

@[simp] lemma approx_hi (n : ℕ) : (approx n).hi = n := (exists_approx n).choose_spec.2.1

lemma approx_mesh (n : ℕ) : (approx n).mesh ≤ 1 / (n + 1 : ℝ) :=
  (exists_approx n).choose_spec.2.2

lemma tendsto_approx_mesh : Tendsto (fun n => (approx n).mesh) atTop (𝓝 0) :=
  squeeze_zero (fun _ => mesh_nonneg _) approx_mesh tendsto_one_div_add_atTop_nhds_zero_nat

variable {X : Type*} [Flags X] [CutTheory X]

lemma round_clip (x : X) : g.round (clip x g.lo g.hi) = g.round x := by
  apply (g.supports_round _).ext (g.supports_round _)
  intro i
  rw [cut_round, cut_round, cut_clip,
    ite_eq_right (not_le.mpr ((g.lo_le _).trans_lt (g.lt_succ i))), ite_eq_left (g.le_hi _)]

lemma round_le {x : X} (h : anchor g.lo ≤ x) : g.round x ≤ x := by
  apply le_iff_cut.mpr
  intro t
  cases t using g.cases with
  | lo k =>
    rw [anchor_le_iff.mp ((anchor_mono k).trans h)]
    exact le_top
  | hi k => rw [(g.supports_round x).hi k]; exact bot_le
  | gap i l r =>
    rw [(g.supports_round x).gap i l r, cut_round]
    exact antitone_cut x r

lemma le_shift_round {x : X} (h : x ≤ anchor g.hi) : x ≤ shift (g.round x) g.mesh := by
  apply le_iff_cut.mpr
  intro t
  rw [cut_shift]
  obtain ⟨t, rfl⟩ := (Equiv.addRight g.mesh).surjective t
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  cases t using g.cases with
  | lo k => rw [(g.supports_round x).lo k]; exact le_top
  | hi k =>
    rw [le_anchor_iff.mp h _ (k.trans_le (le_add_of_nonneg_right g.mesh_nonneg))]
    exact bot_le
  | gap i l r =>
    rw [(g.supports_round x).gap i l r, cut_round]
    apply antitone_cut
    have h := g.jump_le i
    unfold jump at h
    linarith

lemma dist_round {x : X} (h : InCap g.lo g.hi x) :
    dist (g.round x) x ≤ √(rate X) * g.mesh := by
  apply (dist_mono_left (g.round_le h.1) (g.le_shift_round h.2)).trans_eq
  rw [dist_comm, dist_to_shift, abs_of_nonneg g.mesh_nonneg]

lemma dist_round_clip (x : X) :
    dist (g.round x) (clip x g.lo g.hi) ≤ √(rate X) * g.mesh := by
  simpa only [round_clip] using g.dist_round (inCap_clip x g.lo_le_hi)

lemma tendsto_round_of_clip {ι : Type*} {l : Filter ι} {s : ι → Levels}
    (hm : Tendsto (fun i => (s i).mesh) l (𝓝 0)) {x : ι → X} {a : X}
    (h : Tendsto (fun i => clip (x i) (s i).lo (s i).hi) l (𝓝 a)) :
    Tendsto (fun i => (s i).round (x i)) l (𝓝 a) := by
  apply h.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (dist_comm ..).trans_le (dist_round_clip ..)) ?_
  simpa only [mul_zero] using hm.const_mul (√(rate X))

lemma tendsto_round_approx (x : X) : Tendsto (fun n => (approx n).round x) atTop (𝓝 x) := by
  apply tendsto_round_of_clip tendsto_approx_mesh
  simp only [approx_lo, approx_hi]
  exact (bt_tight x).tendsto_clip.comp tendsto_natCast_atTop_atTop

end OAI.NumberTheory.ShaFiniteness.Levels
