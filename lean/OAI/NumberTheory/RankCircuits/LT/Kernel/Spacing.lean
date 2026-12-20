module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.GroundFloor
public import OAI.NumberTheory.RankCircuits.LT.Match.Dome
public import OAI.NumberTheory.RankCircuits.LT.Base.Dial

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

open scoped Pointwise

/-- Enough points in a compact force a close pair. -/
lemma collision {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsCompact C) (R : X → X → Prop)
    (h : ∀ x, ∀ᶠ y : X × X in 𝓝 (x,x), R y.1 y.2) :
    ∃ N : ℕ, ∀ f : Fin N → X, (∀ i, f i ∈ C) →
      ∃ i j, i ≠ j ∧ R (f i) (f j) := by
  simp only [nhds_prod_eq] at h
  choose T hT mem using fun x => mem_prod_same_iff.mp (h x)
  obtain ⟨s, -, cover⟩ := hC.elim_nhds_subcover T (fun x _ => hT x)
  refine ⟨s.card + 1, fun f hf => ?_⟩
  have hits i : ∃ x : s, f i ∈ T x := by
    obtain ⟨x, hx, hxi⟩ := Set.mem_iUnion₂.mp (cover (hf i))
    exact ⟨⟨x,hx⟩, hxi⟩
  choose g hg using hits
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  refine ⟨i,j,ne,mem (g i) (a := (f i, f j)) ⟨hg i, ?_⟩⟩
  rw [e]; exact hg j

variable (K)

lemma rear_dial (n : ℕ) :
    (Ade.dial K s ^ n)⁻¹ = Ade.dial K (-(n*s)) := by
  rw [Ade.base_dial_pow, inv_eq_of_mul_eq_one_right
    (show _ * Ade.dial K (-(n*s)) = 1 by rw [← Ade.dial_add, add_neg_cancel, Ade.dial_zero])]

lemma dial_none (t : ℝ) :
    (Ade.dial K t).val none = algebraMap ℝ (B K none) (Real.exp t) := by
  simp [Ade.dial, Ade.postU]

lemma dial_some (t : ℝ) (p) : (Ade.dial K t).val (some p) = 1 := by
  simp [Ade.dial, Ade.postU, Ade.post_apply_of_ne]

lemma rear_box (n i : ℕ) (hi : (i : ℝ) ≤ Real.exp s ^ n) :
    (Ade.dial K s ^ n)⁻¹.val * Ade.diag (i : K) ∈ Ade.box K := by
  rw [rear_dial]
  apply Ade.box_iff.mpr
  rintro (_|p)
  · rw [Ade.mul_apply, Ade.diag_apply, map_natCast, dial_none,
      ← map_natCast (algebraMap ℝ (B K none)), ← map_mul, norm_algebraMap, norm_one, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.exp_neg, Real.exp_nat_mul]
    exact (inv_mul_le_one₀ (by positivity)).mpr hi
  · rw [Ade.mul_apply, Ade.diag_apply, map_natCast, dial_some, one_mul]
    exact IsUltrametricDist.norm_natCast_le_one _ _

lemma rear_box_one (hs : 0 < s) (n : ℕ) :
    (Ade.dial K s ^ n)⁻¹.val ∈ Ade.box K := by
  simpa using rear_box K n 1 (s := s)
    (by simpa using one_le_pow₀ (n := n) (Real.one_lt_exp_iff.mpr hs).le)

variable {K}

/-- Many integers remain in the additive box after inverse scaling. -/
lemma rear_family (hs : 0 < s) (N : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin N, (Ade.dial K s ^ n)⁻¹.val * Ade.diag (i.val : K) ∈ Ade.box K := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.mpr hs)).eventually
    (eventually_ge_atTop (N : ℝ))] with n hn i
  exact rear_box K n i ((Nat.cast_le.mpr i.isLt.le).trans hn)

/-- Thus forward scaling pushes nonzero principal adeles out of any compact:
otherwise the many integers would contradict discreteness. -/
lemma dial_depart (hs : 0 < s) {C : Set (Ade K)} (hC : IsCompact C) :
    ∀ᶠ n : ℕ in atTop, ∀ y : K,
      (Ade.dial K s : Ade K) ^ n * Ade.diag y ∈ C → y = 0 := by
  let S := Ade.diag ⁻¹' (Ade.box K * C)
  have := (Ade.finite_diag (Ade.box_compact.mul hC)).fintype
  let N := Fintype.card S + 1
  filter_upwards [rear_family (K := K) hs N] with n hn y hy
  have mem (i : Fin N) : (i.val : K) * y ∈ S := by
    refine ⟨_, hn i, _, hy, ?_⟩
    beta_reduce
    rw [mul_mul_mul_comm, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_mul, map_mul]
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨_, mem i⟩ : S)) (by simp [N])
  by_contra h
  exact hij (Fin.ext (Nat.cast_injective (mul_right_cancel₀ h (congrArg Subtype.val e))))

variable (K)

private lemma wall_id (hs : 0 < s) :
    ∀ᶠ x : G in 𝓝 1, ∀ γ, wall K s γ = x → γ = 1 := by
  -- First avoid nonzero dial exponents by determinant mass.
  let r := Ade.mass (Ade.dial K s)
  have hr : 1 < r := Ade.dome_high K hs
  have hm : ∀ᶠ x : G in 𝓝 1, Ade.mass x.det ∈ Set.Ioo (r ^ (-1:ℤ)) (r ^ (1:ℤ)) := by
    apply (Ade.continuous_mass.comp continuous_det).continuousAt.eventually
    exact Ioo_mem_nhds (by simpa using inv_lt_one_of_one_lt₀ hr) (by simpa)
  have aux {f : G → Ade K} (hf : Continuous f) :
      ∀ᶠ x : G in 𝓝 1, ∀ y, Ade.diag y = f x - f 1 → y = 0 := by
    have h := (hf.sub (continuous_const (y := f 1))).tendsto 1
    simp only [Pi.sub_apply, sub_self] at h
    exact h.eventually (Ade.isolated K)
  filter_upwards [hm, aux continuous_a, aux continuous_b, aux continuous_c,
    aux continuous_d]
  rintro _ hm ha hb hc hd ⟨g,j⟩ rfl
  let k := Multiplicative.toAdd j
  rw [wall_apply, map_mul, det_scalar, det_map, Ade.mass_mul] at hm
  change Ade.mass ((Ade.dial K s ^ k)^2) * Ade.mass (Ade.diagU g.det) ∈ _ at hm
  rw [Ade.mass_diag, mul_one, sq, ← zpow_add, Ade.dome_zpow] at hm
  have h1 : -1 < k + k := (zpow_right_strictMono₀ hr).lt_iff_lt.mp hm.1
  have h2 : k + k < 1 := (zpow_right_strictMono₀ hr).lt_iff_lt.mp hm.2
  have : j = 1 := show k = 0 by omega
  subst j
  rw [wall_main] at ha hb hc hd
  refine Prod.ext (show g = 1 from GL2.ext ?_ ?_ ?_ ?_) rfl
  · exact sub_eq_zero.mp (ha _ (by simp))
  · exact sub_eq_zero.mp (hb _ (by simp))
  · exact sub_eq_zero.mp (hc _ (by simp))
  · exact sub_eq_zero.mp (hd _ (by simp))

lemma wall_injective (hs : 0 < s) : Function.Injective (wall K s) := by
  intro γ δ h
  exact div_eq_one.mp ((wall_id K hs).self_of_nhds _ (by rw [map_div, h, div_self']))

variable {K}

lemma wall_discrete (hs : 0 < s) {C : Set G} (hC : IsCompact C) :
    (wall K s ⁻¹' C).Finite := by
  obtain ⟨N, hN⟩ := collision hC
    (fun x y => ∀ γ, wall K s γ = x / y → γ = 1) (by
      intro x
      have h := (continuous_fst.div' continuous_snd).tendsto (x,x)
      simp only [Pi.div_apply, div_self'] at h
      exact h.eventually (wall_id K hs))
  by_contra hi
  let f := Set.Infinite.natEmbedding _ hi
  obtain ⟨i, j, ne, h⟩ := hN (fun i => wall K s (f i)) (fun i => (f i).property)
  exact ne (Fin.ext (f.injective (Subtype.ext (div_eq_one.mp (h _ (map_div ..))))))


end OAI.NumberTheory.RankCircuits.LT.Kernel
