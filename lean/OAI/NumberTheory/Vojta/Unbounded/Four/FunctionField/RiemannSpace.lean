module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Degree

/-!
# Riemann spaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open Module Filter

variable {F : Type} [Field F] [Algebra K F]
variable {D E : Divisor F} {x y : F} {P : Place F}

theorem mem_space_iff : x ∈ space D ↔ x = 0 ∨ ∀ P, -D P ≤ P.ord x := .rfl

theorem mem_space (hx : x ≠ 0) : x ∈ space D ↔ ∀ P, -D P ≤ P.ord x :=
  or_iff_right hx

theorem space_mono (h : D ≤ E) : space D ≤ space E := by
  intro x hx
  rw [mem_space_iff] at *
  exact hx.imp_right fun hx P => (neg_le_neg (h P)).trans (hx P)

@[simp] theorem one_mem_space : (1 : F) ∈ space D ↔ 0 ≤ D := by
  rw [mem_space one_ne_zero]
  simp only [Place.ord_one, neg_nonpos]
  rfl

theorem algebraMap_mem_space (h : 0 ≤ D) (a : K) : algebraMap K F a ∈ space D :=
  mem_space_iff.mpr (.inr fun P => by rw [Place.ord_algebraMap, neg_nonpos]; exact h P)

theorem mem_space_sub_single (hx : x ≠ 0) (hxD : x ∈ space D) :
    x ∈ space (D - Finsupp.single P 1) ↔ -D P < P.ord x := by
  rw [mem_space hx]
  refine ⟨fun h => ?_, fun h Q => ?_⟩
  · specialize h P
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h
    omega
  · rw [Finsupp.sub_apply]
    by_cases e : Q = P
    · subst Q
      rw [Finsupp.single_eq_same]
      omega
    rw [Finsupp.single_eq_of_ne e, sub_zero]
    exact (mem_space hx).mp hxD Q

section
variable [DivisorTheory] [IsCurve F]

theorem mem_space_divs (hx : x ≠ 0) : x ∈ space D ↔ 0 ≤ divs x + D := by
  rw [mem_space hx, ← neg_le_iff_add_nonneg, Finsupp.le_def]
  simp only [Finsupp.neg_apply, divs_apply]

theorem mem_space_poles (h : 0 ≤ D) : x ∈ space D ↔ poles x ≤ D := by
  by_cases hx : x = 0
  · simp [hx, h]
  rw [mem_space_divs hx, poles_le_iff h, neg_le_iff_add_nonneg']

theorem mul_mem_space (hx : x ∈ space D) (hy : y ∈ space E) :
    x * y ∈ space (D + E) := by
  by_cases h : x * y = 0
  · simp [h]
  obtain ⟨hx',hy'⟩ := mul_ne_zero_iff.mp h
  rw [mem_space_divs h, divs_mul hx' hy', add_add_add_comm]
  exact add_nonneg ((mem_space_divs hx').mp hx) ((mem_space_divs hy').mp hy)

theorem space_bot_of_neg (h : deg D < 0) : space D = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  by_contra hn
  have := deg_nonneg ((mem_space_divs hn).mp hx)
  rw [map_add, deg_divs, zero_add] at this
  exact h.not_ge this


private theorem step (D : Divisor F) (P : Place F) :
    ∃ y : F, y ≠ 0 ∧ space D ≤ space (D - Finsupp.single P 1) ⊔ Submodule.span K {y} := by
  by_cases hh : ∀ y ∈ space D, y ≠ 0 → -D P < P.ord y
  · refine ⟨1, one_ne_zero, le_trans ?_ le_sup_left⟩
    intro x hxD
    by_cases hx : x = 0
    · simp [hx]
    exact (mem_space_sub_single hx hxD).mpr (hh x hxD hx)
  push Not at hh
  obtain ⟨y, hyD, hy, hyP⟩ := hh
  have ey : P.ord y = -D P := le_antisymm hyP ((mem_space hy).mp hyD P)
  refine ⟨y, hy, fun x hxD => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hr : P.Reg (x / y) := by
    rw [P.reg_div_iff hx hy, ey]
    exact (mem_space hx).mp hxD P
  let a := P.res (x / y)
  let z := x - a • y
  refine Submodule.mem_sup.mpr
    ⟨z, ?_, a • y, Submodule.mem_span_singleton.mpr ⟨a,rfl⟩, sub_add_cancel ..⟩
  by_cases hz : z = 0
  · simp [hz]
  have hzD : z ∈ space D := (space D).sub_mem hxD ((space D).smul_mem a hyD)
  rw [mem_space_sub_single hz hzD]
  have hzdiv : P.Van (z / y) := by
    unfold z
    rw [sub_div, Algebra.smul_def, mul_div_cancel_right₀ _ hy]
    exact P.van_sub_res hr
  rwa [P.van_iff (div_ne_zero hz hy), P.ord_div hz hy, ey, sub_pos] at hzdiv

instance space_finite (D : Divisor F) : Module.Finite K (space D) := by
  induction D using (measure (fun D : Divisor F => (deg D + 1).toNat)).wf.induction with
  | h D ih =>
    by_cases h : deg D < 0
    · rw [space_bot_of_neg h]
      infer_instance
    obtain ⟨P⟩ := nonempty_place F
    have := ih (D - Finsupp.single P 1) (by
      change (deg _ + 1).toNat < (deg _ + 1).toNat
      rw [map_sub, deg_single]; omega)
    obtain ⟨y, -, le⟩ := step D P
    exact Submodule.finiteDimensional_of_le le

theorem ell_sub_single (D : Divisor F) (P : Place F) :
    ell D ≤ ell (D - Finsupp.single P 1) + 1 := by
  obtain ⟨y, hy, le⟩ := step D P
  refine (Submodule.finrank_mono le).trans ?_
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by
    rw [finrank_span_singleton hy]; exact le_rfl)


theorem ell_mono (h : D ≤ E) : ell D ≤ ell E :=
  Submodule.finrank_mono (space_mono h)

theorem ell_zero_iff : ell D = 0 ↔ space D = ⊥ :=
  Submodule.finrank_eq_zero

theorem ell_of_neg (h : deg D < 0) : ell D = 0 :=
  ell_zero_iff.mpr (space_bot_of_neg h)

theorem ell_pos_iff :
    0 < ell D ↔ ∃ x ∈ space D, x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, Ne, ell_zero_iff,
    Submodule.eq_bot_iff]
  simp

theorem ell_pos_iff_effective :
    0 < ell D ↔ ∃ x, x ≠ 0 ∧ 0 ≤ divs x + D := by
  rw [ell_pos_iff]
  refine exists_congr fun x => ?_
  rw [and_comm]
  exact and_congr_right fun hx => mem_space_divs hx

theorem ell_jump_iff :
    ell (D - Finsupp.single P 1) < ell D ↔
      ∃ x ∈ space D, x ≠ 0 ∧ P.ord x = -D P := by
  have le := space_mono (D := D - Finsupp.single P 1)
    (E := D) (sub_le_self D (Finsupp.single_nonneg.mpr zero_le_one))
  constructor
  · intro lt
    have ne : space (D - Finsupp.single P 1) ≠ space D := fun eq =>
      lt.ne (congrArg (fun s : Submodule K F => finrank K s) eq)
    obtain ⟨x, hxD, hx⟩ := SetLike.exists_of_lt (lt_of_le_of_ne le ne)
    have hne : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
    rw [mem_space_sub_single hne hxD, not_lt] at hx
    exact ⟨x, hxD, hne, hx.antisymm ((mem_space hne).mp hxD P)⟩
  · rintro ⟨x, hxD, hne, hord⟩
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge le fun ge =>
        ((mem_space_sub_single hne hxD).mp (ge hxD)).ne hord.symm)

theorem deficiency_mono (h : D ≤ E) : deg D - ell D ≤ deg E - ell E := by
  obtain ⟨G,hG,rfl⟩ : ∃ G, 0 ≤ G ∧ E = D + G :=
    ⟨E-D, sub_nonneg.mpr h, (add_sub_cancel D E).symm⟩
  clear h
  refine divisor_nonneg_induction
    (M := fun C => deg D - ell D ≤ deg (D + C) - ell (D+C)) (by simp) ?_ G hG
  intro C _ ih P
  refine ih.trans ?_
  rw [← add_assoc, map_add deg (D+C), deg_single]
  have := ell_sub_single (D+C+Finsupp.single P 1) P
  rw [add_sub_cancel_right] at this
  omega


theorem ell_le_deg (h : 0 ≤ deg D) : (ell D : ℤ) ≤ deg D + 1 := by
  obtain ⟨P⟩ := nonempty_place F
  let E := D - Finsupp.single P (deg D + 1)
  have he : deg E = -1 := by
    unfold E; rw [map_sub, deg_single]; omega
  have le : E ≤ D := sub_le_self D (Finsupp.single_nonneg.mpr (by omega))
  have := deficiency_mono le
  rw [ell_of_neg (by omega), he] at this
  omega

@[simp] theorem ell_zero : ell (0 : Divisor F) = 1 := by
  have pos : 0 < ell (0 : Divisor F) := ell_pos_iff.mpr ⟨1, by simp, one_ne_zero⟩
  have := ell_le_deg (D := (0 : Divisor F)) (by simp)
  rw [map_zero] at this
  omega

theorem exists_nonconstant_mem (h : 1 < ell D) : ∃ x ∈ space D, Nonconstant x := by
  by_contra! hn
  have le : space D ≤ space 0 := by
    intro x hx
    obtain ⟨a,rfl⟩ := not_nonconstant_iff.mp (hn x hx)
    exact algebraMap_mem_space le_rfl a
  have : ell D ≤ ell (0 : Divisor F) := Submodule.finrank_mono le
  rw [ell_zero] at this
  omega

theorem mem_space_divs_add (hx : x ≠ 0) :
    y ∈ space (divs x + D) ↔ y * x ∈ space D := by
  by_cases hy : y = 0
  · simp [hy]
  rw [mem_space_divs hy, mem_space_divs (mul_ne_zero hy hx), divs_mul hy hx, add_assoc]


theorem ell_divs_add (x : F) (D : Divisor F) : ell (divs x + D) = ell D := by
  by_cases hx : x = 0
  · simp [hx]
  have le (z : F) (hz : z ≠ 0) (E : Divisor F) : ell (divs z + E) ≤ ell E := by
    let f : space (divs z + E) →ₗ[K] space E :=
      (LinearMap.mulRight K z).restrict fun _ hy => (mem_space_divs_add hz).mp hy
    exact LinearMap.finrank_le_finrank_of_injective (f := f)
      fun _ _ h => Subtype.ext (mul_right_cancel₀ hz (congrArg Subtype.val h))
  exact le_antisymm (le x hx D) (by simpa using le x⁻¹ (inv_ne_zero hx) (divs x + D))


theorem poles_single_of_ord
    {n : ℤ} (hn : 0 ≤ n)
    (hm : x ∈ space (Finsupp.single P n)) (hord : P.ord x = -n) :
    poles x = Finsupp.single P n := by
  refine le_antisymm ((mem_space_poles (Finsupp.single_nonneg.mpr hn)).mp hm)
    ((single_le_divisor (poles_nonneg x)).mpr ?_)
  rw [poles_apply, hord, neg_neg]
  exact le_max_left ..

theorem Place.exists_poles_single_of_jump (P : Place F) {n : ℤ} (hn : 0 ≤ n)
    (hj : ell (Finsupp.single P (n-1)) < ell (Finsupp.single P n)) :
    ∃ x, poles x = Finsupp.single P n := by
  rw [Finsupp.single_sub, ell_jump_iff] at hj
  obtain ⟨x, hm, -, ho⟩ := hj
  exact ⟨x, poles_single_of_ord hn hm (by simpa using ho)⟩

end

variable [IsCurve F] [RiemannRochBounds]

theorem exists_effective (h : (genus F : ℤ) ≤ deg D) : ∃ x, x ≠ 0 ∧ 0 ≤ divs x + D :=
  ell_pos_iff_effective.mp (by have := rr_lower D; omega)

theorem ell_genus_zero (hg : genus F = 0) (hD : 0 ≤ deg D) :
    (ell D : ℤ) = deg D + 1 := by
  have := ell_le_deg hD
  have := rr_lower D
  omega


theorem section_high (F : Type) [Field F] [Algebra K F] [IsCurve F] :
    ∃ m : ℤ, ∀ D : Divisor F, m ≤ deg D → ∀ P,
      ∃ x ∈ space D, x ≠ 0 ∧ P.ord x = -D P := by
  obtain ⟨m,hm⟩ := rr_high F
  refine ⟨m+1, fun D hD P => ell_jump_iff.mp ?_⟩
  have hd := hm D (by omega)
  have he := hm (D - Finsupp.single P 1) (by rw [map_sub, deg_single]; omega)
  rw [map_sub, deg_single] at he
  omega

theorem Place.exists_poles_single (P : Place F) :
    ∀ᶠ n : ℤ in atTop, ∃ x, poles x = Finsupp.single P n := by
  obtain ⟨m,hm⟩ := section_high F
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (0 : ℤ)] with n hn h0
  obtain ⟨x, hx, -, ho⟩ := hm (Finsupp.single P n) (by rwa [deg_single]) P
  exact ⟨x, poles_single_of_ord h0 hx (by simpa using ho)⟩

end OAI.NumberTheory.Vojta.Unbounded.Four
