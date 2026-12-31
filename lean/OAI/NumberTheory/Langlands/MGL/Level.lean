module

public import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
public import OAI.NumberTheory.Langlands.MGL.Topology
public import OAI.NumberTheory.Langlands.MGL.Arch
import OAI.NumberTheory.Langlands.MGL.Congruence

/-!
# Adelic levels
-/

@[expose] public section

noncomputable section

open Filter Topology Set NumberField

namespace OAI.NumberTheory.Langlands.MGL

open Langlands

variable {n : ℕ} {F : Type} [Field F] [NumberField F] {m m' : ℕ}
local notation "G" => MGL n (Adele F)

section ord

variable (v : FinPlace F)

/-- Exponent of level at a finite place (junk value for zero level). -/
def levelOrd (m : ℕ) : ℕ := (ordInt (m : v.Comp)).toNat

lemma levelOrd_cast (hm : m ≠ 0) :
    (levelOrd v m : ℤ) = ordInt (m : v.Comp) := by
  refine Int.toNat_of_nonneg (WithTop.coe_le_coe.mp ?_)
  rw [coe_ordInt (Nat.cast_ne_zero.mpr hm), WithTop.coe_zero]
  exact ord_nonneg.mpr (IsUltrametricDist.norm_natCast_le_one _ _)

lemma levelOrd_ord (hm : m ≠ 0) :
    (levelOrd v m : WithTop ℤ) = ord v.Comp m := by
  rw [← WithTop.coe_natCast, levelOrd_cast v hm]
  exact coe_ordInt (Nat.cast_ne_zero.mpr hm)

lemma levelOrd_radius (hm : m ≠ 0) :
    ‖(uniformizer v.Comp : v.Comp)‖ ^ levelOrd v m = ‖(m : v.Comp)‖ := by
  rw [← ordRadius_natCast, levelOrd_ord v hm, ordRadius_ord]

lemma levelOrd_mul (hm : m ≠ 0) (hm' : m' ≠ 0) :
    levelOrd v (m * m') = levelOrd v m + levelOrd v m' := by
  rw [← Nat.cast_inj (R := ℤ), levelOrd_cast v (mul_ne_zero hm hm'), Nat.cast_add,
    levelOrd_cast v hm, levelOrd_cast v hm', Nat.cast_mul]
  exact ordInt_mul (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hm')

@[simp]
lemma levelOrd_one : levelOrd v 1 = 0 := by simp [levelOrd]

lemma levelOrd_pow (hm : m ≠ 0) (e : ℕ) :
    levelOrd v (m ^ e) = e * levelOrd v m := by
  induction e with
  | zero => simp
  | succ i ih => rw [pow_succ, levelOrd_mul v (pow_ne_zero _ hm) hm, ih, Nat.succ_mul]

lemma levelOrd_mono (h : m ∣ m') (hm' : m' ≠ 0) :
    levelOrd v m ≤ levelOrd v m' := by
  obtain ⟨a, rfl⟩ := h
  rw [levelOrd_mul v (left_ne_zero_of_mul hm') (right_ne_zero_of_mul hm')]
  exact Nat.le_add_right _ _

lemma levelOrd_resChar : 0 < levelOrd v (resChar v.Comp).val := by
  rw [← Nat.cast_pos (α := ℤ), ← WithTop.coe_lt_coe, WithTop.coe_natCast, WithTop.coe_zero,
    levelOrd_ord v (resChar _).prop.ne_zero, ord_pos, norm_resChar]
  exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (resChar _).prop.one_lt)

lemma eventually_levelOrd (hm : m ≠ 0) :
    ∀ᶠ v : FinPlace F in cofinite, levelOrd v m = 0 := by
  filter_upwards [Place.eventually_iff_finite.mp (Place.eventually_algebraMap_mem_ring
    (m : F)⁻¹)] with v hv
  change ‖algebraMap F v.Comp (m : F)⁻¹‖ ≤ 1 at hv
  rw [map_inv₀, map_natCast, norm_inv, inv_le_one₀
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hm))] at hv
  rw [← Nat.cast_inj (R := ℤ), ← WithTop.coe_eq_coe, Nat.cast_zero, WithTop.coe_zero,
    WithTop.coe_natCast, levelOrd_ord v hm, ord_eq_zero]
  exact le_antisymm (IsUltrametricDist.norm_natCast_le_one _ _) hv

end ord

section localAt

lemma levelAt_finite (hm : m ≠ 0) (v : FinPlace F) :
    levelAt n m v.toPlace = congrK n v.Comp (levelOrd v m) :=
  ite_eq_right hm

@[simp]
lemma levelAt_infinite (v : InfinitePlace F) :
    levelAt n m v.toPlace = ⊥ := rfl

@[simp]
lemma levelAt_zero (v : Place F) :
    levelAt n 0 v = ⊥ := by cases v <;> simp [levelAt]

@[simp]
lemma levelAt_one_finite (v : FinPlace F) :
    levelAt n 1 v.toPlace = maxK n v.Comp := by
  rw [levelAt_finite one_ne_zero, levelOrd_one, congrK_zero]

lemma levelAt_le (h : m ∣ m') (v : Place F) :
    levelAt n m' v ≤ levelAt n m v := by
  by_cases hm' : m' = 0
  · rw [hm', levelAt_zero]; exact bot_le
  cases v with
  | infinite _ => exact le_rfl
  | finite v =>
    rw [levelAt_finite hm' v, levelAt_finite (ne_zero_of_dvd_ne_zero hm' h) v]
    exact antitone_congrK (levelOrd_mono v h hm')

lemma levelAt_le_maxK (v : Place F) : levelAt n m v ≤ maxK n v.Comp := by
  apply (levelAt_le (one_dvd m) v).trans
  cases v with
  | infinite _ => exact bot_le
  | finite v => exact (levelAt_one_finite v).le

lemma eventually_levelAt (hm : m ≠ 0) :
    ∀ᶠ v : Place F in cofinite, levelAt n m v = maxK n v.Comp := by
  rw [Place.eventually_iff_finite]
  filter_upwards [eventually_levelOrd hm] with v hv
  rw [levelAt_finite hm v, hv, congrK_zero]

lemma mem_levelAt (v : FinPlace F) {g : MGL n v.Comp} :
    g ∈ levelAt n m v.toPlace ↔ g ∈ maxK n v.Comp ∧
      ∀ i j, ‖(g.val - 1) i j‖ ≤ ‖(m : v.Comp)‖ := by
  by_cases hm : m = 0
  · subst m
    simp only [levelAt_zero, Subgroup.mem_bot, Nat.cast_zero, norm_zero,
      norm_le_zero_iff, Matrix.sub_apply, sub_eq_zero]
    exact ⟨by rintro rfl; exact ⟨Subgroup.one_mem _, fun _ _ ↦ rfl⟩,
      fun h ↦ Units.ext (Matrix.ext h.2)⟩
  rw [levelAt_finite hm, mem_congrK_norm, levelOrd_radius v hm]

lemma maxK_le_normalizer_levelAt (v : Place F) :
    maxK n v.Comp ≤ Subgroup.normalizer (levelAt n m v) := by
  by_cases hm : m = 0
  · rw [hm, levelAt_zero, Subgroup.normalizer_eq_top]; exact le_top
  cases v with
  | infinite w => rw [levelAt_infinite w, Subgroup.normalizer_eq_top]; exact le_top
  | finite v =>
    rw [levelAt_finite hm v]
    exact maxK_le_normalizer_congrK

variable (n m)

lemma isCompact_levelAt (v : Place F) :
    IsCompact (levelAt n m v : Set (MGL n v.Comp)) := by
  by_cases hm : m = 0
  · rw [hm, levelAt_zero]; exact isCompact_singleton
  cases v with
  | infinite _ => exact isCompact_singleton
  | finite v =>
    rw [levelAt_finite hm v]
    exact isCompact_congrK ..

variable {m}

lemma isOpen_levelAt (hm : m ≠ 0) (v : FinPlace F) :
    IsOpen (levelAt n m v.toPlace : Set (MGL n v.Comp)) := by
  rw [levelAt_finite hm v]; exact isOpen_congrK ..

variable {n}

lemma exists_levelAt (v : Place F) {U : Set (MGL n v.Comp)} (h : U ∈ 𝓝 1) :
    ∃ m, 0 < m ∧ (levelAt n m v : Set (MGL n v.Comp)) ⊆ U := by
  cases v with
  | infinite _ => exact ⟨1, one_pos, singleton_subset_iff.mpr (mem_of_mem_nhds h)⟩
  | finite v =>
    obtain ⟨e, -, he⟩ := exists_congrK_subset h
    have hp := (resChar v.Comp).prop.pos
    refine ⟨_, pow_pos hp e, ?_⟩
    rw [levelAt_finite (pow_pos hp e).ne' v, levelOrd_pow v hp.ne']
    have hl : e ≤ e * levelOrd v (resChar v.Comp).val :=
      Nat.le_mul_of_pos_right e (levelOrd_resChar v)
    exact fun _ hx ↦ he (antitone_congrK hl hx)

end localAt

lemma levelK_le (h : m ∣ m') : levelK n F m' ≤ levelK n F m :=
  fun _ hg ↦ mem_levelK.mpr fun v ↦ levelAt_le h v (mem_levelK.mp hg v)

lemma levelK_le_adelK : levelK n F m ≤ adelK n F :=
  fun _ h ↦ mem_adelK.mpr fun v ↦ levelAt_le_maxK v (mem_levelK.mp h v)

lemma mem_levelK_iff {g : G} :
    g ∈ levelK n F m ↔ g ∈ FinGL n F ∧
      ∀ v : FinPlace F, eval v.toPlace g ∈ levelAt n m v.toPlace := by
  refine ⟨fun h ↦ ⟨levelK_le_finGL _ h, fun _ ↦ mem_levelK.mp h _⟩, fun h ↦
    mem_levelK.mpr ?_⟩
  rintro (v|v)
  · exact h.2 v
  · exact mem_finGL.mp h.1 v

@[simp]
lemma levelK_zero : levelK n F 0 = ⊥ := by
  refine le_bot_iff.mp (fun g h ↦ ext_eval fun v ↦ ?_)
  rw [map_one]
  simpa using mem_levelK.mp h v

lemma levelK_one : levelK n F 1 = FinGL n F ⊓ adelK n F := by
  refine le_antisymm (le_inf (levelK_le_finGL _) levelK_le_adelK)
    (fun _ h ↦ mem_levelK_iff.mpr ⟨h.1, fun v ↦ ?_⟩)
  rw [levelAt_one_finite]
  exact mem_adelK.mp h.2 _

lemma adelK_le_normalizer_levelK : adelK n F ≤ Subgroup.normalizer (levelK n F m) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro g
  simp only [mem_levelK, map_mul, map_inv]
  exact forall_congr' fun v ↦ Subgroup.mem_normalizer_iff.mp
    (maxK_le_normalizer_levelAt v (mem_adelK.mp hx v)) _

lemma conj_mem_levelK {x g : G} (hx : x ∈ adelK n F) (hg : g ∈ levelK n F m) :
    x * g * x⁻¹ ∈ levelK n F m :=
  (Subgroup.mem_normalizer_iff.mp (adelK_le_normalizer_levelK hx) g).mp hg

lemma single_mem_levelK (v : Place F) (g : MGL n v.Comp) :
    single v g ∈ levelK n F m ↔ g ∈ levelAt n m v := by
  refine ⟨fun h ↦ by simpa using mem_levelK.mp h v,
    fun h ↦ mem_levelK.mpr fun w ↦ ?_⟩
  rcases eq_or_ne w v with rfl|hne
  · simpa using h
  rw [eval_single_of_ne hne]
  exact Subgroup.one_mem _

lemma single_mem_adelK (v : Place F) (g : MGL n v.Comp) :
    single v g ∈ adelK n F ↔ g ∈ maxK n v.Comp := by
  refine ⟨fun h ↦ by simpa using mem_adelK.mp h v,
    fun h ↦ mem_adelK.mpr fun w ↦ ?_⟩
  rcases eq_or_ne w v with rfl|hne
  · simpa using h
  rw [eval_single_of_ne hne]
  exact Subgroup.one_mem _

lemma finite_mem_levelK_one {g : G} (hg : g ∈ adelK n F) :
    (finite g).val ∈ levelK n F 1 := by
  refine mem_levelK_iff.mpr ⟨(finite g).prop, fun v ↦ ?_⟩
  rw [levelAt_one_finite, eval_finite]
  exact mem_adelK.mp hg _

variable (n F m)

/-- Level as a subgroup of the finite adelic factors. -/
abbrev finLevel : Subgroup (FinGL n F) :=
  (levelK n F m).subgroupOf (FinGL n F)

lemma isCompact_levelK : IsCompact (levelK n F m : Set G) :=
  isCompact_box (isCompact_levelAt n m)
    (Eventually.of_forall fun v ↦ levelAt_le_maxK v)

instance : CompactSpace (levelK n F m) :=
  isCompact_iff_compactSpace.mp (isCompact_levelK ..)

lemma isCompact_finLevel : IsCompact (finLevel n F m : Set (FinGL n F)) :=
  isClosed_finGL.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_levelK ..)

instance : CompactSpace (finLevel n F m) :=
  isCompact_iff_compactSpace.mp (isCompact_finLevel ..)

variable {m}

lemma isOpen_finLevel (hm : m ≠ 0) :
    IsOpen (finLevel n F m : Set (FinGL n F)) := by
  let V : (v : Place F) → Set (MGL n v.Comp)
    | .finite v => levelAt n m v.toPlace
    | .infinite _ => Set.univ
  have e : (finLevel n F m : Set (FinGL n F)) =
      Subtype.val ⁻¹' {g : G | ∀ v : Place F, eval v g ∈ V v} := by
    refine Set.ext fun g ↦ ⟨?_, fun h ↦ mem_levelK_iff.mpr ⟨g.prop, fun v ↦ h v.toPlace⟩⟩
    rintro hg (v|v)
    · exact mem_levelK.mp hg v.toPlace
    · trivial
  rw [e]
  refine (isOpen_box ?_ ?_).preimage continuous_subtype_val
  · rintro (v|v)
    · exact isOpen_levelAt n hm v
    · exact isOpen_univ
  · exact Place.eventually_iff_finite.mpr ((Place.eventually_iff_finite.mp
      (eventually_levelAt (n := n) (F := F) hm)).mono fun _ h ↦ by rw [← h])

variable {n F}

lemma exists_levelK {U : Set G} (h : U ∈ 𝓝 1) :
    ∃ m, 0 < m ∧ (levelK n F m : Set G) ⊆ U := by
  obtain ⟨V, ho, h1, he, hs⟩ := exists_box h
  simp only [map_one] at h1
  choose d hd hl using fun v ↦ exists_levelAt v ((ho v).mem_nhds (h1 v))
  have hf := eventually_cofinite.mp he
  refine ⟨∏ v ∈ hf.toFinset, d v, Finset.prod_pos (fun _ _ ↦ hd _),
    fun g hg ↦ hs fun v ↦ ?_⟩
  by_cases e : V v = maxK n v.Comp
  · rw [e]
    exact mem_adelK.mp (levelK_le_adelK hg) v
  exact hl v (levelAt_le (Finset.dvd_prod_of_mem d (hf.mem_toFinset.mpr e)) v
    (mem_levelK.mp hg v))

variable (n F)

lemma basis_finLevel :
    (𝓝 (1 : FinGL n F)).HasBasis (fun m : ℕ ↦ 0 < m)
      (fun m ↦ (finLevel n F m : Set (FinGL n F))) := by
  refine ⟨fun U ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · rw [nhds_subtype] at h
    obtain ⟨V, hv, hs⟩ := h
    obtain ⟨m, hm, hl⟩ := exists_levelK hv
    exact ⟨m, hm, fun _ hg ↦ hs (hl hg)⟩
  · rintro ⟨m, hm, hs⟩
    exact mem_of_superset ((isOpen_finLevel n F hm.ne').mem_nhds (Subgroup.one_mem _)) hs

instance : NonarchimedeanGroup (FinGL n F) where
  is_nonarchimedean U h := by
    obtain ⟨m, hm, hs⟩ := (basis_finLevel n F).mem_iff.mp h
    exact ⟨⟨_, isOpen_finLevel n F hm.ne'⟩, hs⟩

lemma isOpen_arch_mul_levelK (hm : m ≠ 0) {V : Set (ArchGL n F)} (h : IsOpen V) :
    IsOpen {g : G | arch g ∈ V ∧ (finite g).val ∈ levelK n F m} :=
  (h.preimage continuous_arch).inter ((isOpen_finLevel n F hm).preimage continuous_finite)

lemma exists_arch_levelK {U : Set G} (h : U ∈ 𝓝 1) :
    ∃ V ∈ 𝓝 (1 : ArchGL n F), ∃ m : ℕ, 0 < m ∧
      ∀ x ∈ V, ∀ g ∈ levelK n F m, ofArch x * g ∈ U := by
  have ct : Continuous (fun p : ArchGL n F × G ↦ ofArch p.1 * p.2) :=
    (continuous_ofArch.comp continuous_fst).mul continuous_snd
  obtain ⟨V, hV, W, hW, hs⟩ := mem_nhds_prod_iff.mp ((ct.tendsto (1, 1)) (U := U) (by simpa))
  obtain ⟨m, hm, hl⟩ := exists_levelK hW
  exact ⟨V, hV, m, hm, fun x hx g hg ↦ @hs (x, g) ⟨hx, hl hg⟩⟩

end OAI.NumberTheory.Langlands.MGL
