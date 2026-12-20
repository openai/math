module

public import OAI.NumberTheory.RankCircuits.Config.Syntax

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Band


variable (I J : Band)

/-- Open radial interval. -/
def region (I : Band) : Set ℝ := Set.Ioo I.a I.b

instance : Membership ℝ Band := ⟨fun I x => x ∈ I.region⟩

theorem mem {x : ℝ} : x ∈ I ↔ I.a < x ∧ x < I.b := Iff.rfl

theorem mem_region {x : ℝ} : x ∈ I.region ↔ x ∈ I := Iff.rfl

theorem positive {I : Band} {x : ℝ} (h : x ∈ I) : 0 < x :=
  I.pos.trans ((I.mem).mp h).1

/-- Strictly interior band. -/
def Inside : Prop := J.a < I.a ∧ I.b < J.b

/-- Bandwidth. -/
def ell := Real.log (I.b/I.a)

/-- Radial mass. -/
def mu := I.a⁻¹ - I.b⁻¹

theorem ell_pos : 0 < I.ell :=
  Real.log_pos ((one_lt_div I.pos).mpr I.lt)

theorem mu_pos : 0 < I.mu :=
  sub_pos.mpr ((inv_lt_inv₀ I.pos' I.pos).mpr I.lt)

theorem ell_eq : I.ell = Real.log I.b - Real.log I.a :=
  Real.log_div I.pos'.ne' I.pos.ne'

/-- Multiplicative dilation; for nonpositive factor returns the input unchanged. -/
def scale (t : ℝ) : Band :=
  if h : 0 < t then
    ⟨t*I.a,t*I.b,mul_pos h I.pos,mul_lt_mul_of_pos_left I.lt h⟩
  else I

variable {s t : ℝ}

theorem a_scale (h : 0 < t) : (I.scale t).a = t*I.a := by
  rw [scale, dite_eq_left h]

theorem b_scale (h : 0 < t) : (I.scale t).b = t*I.b := by
  rw [scale, dite_eq_left h]

theorem ell_scale (h : 0 < t) : (I.scale t).ell = I.ell := by
  rw [ell, ell, b_scale _ h, a_scale _ h,
    mul_div_mul_left _ _ h.ne']

theorem mu_scale (h : 0 < t) : (I.scale t).mu = I.mu / t := by
  rw [mu, mu, b_scale _ h, a_scale _ h, mul_inv_rev, mul_inv_rev, ← sub_mul,
    ← div_eq_mul_inv]

theorem scale_mul (h : 0 < t) (h' : 0 < s) :
    I.scale (t*s) = (I.scale s).scale t := by
  ext
  · rw [a_scale _ (mul_pos h h'), a_scale _ h, a_scale _ h', mul_assoc]
  · rw [b_scale _ (mul_pos h h'), b_scale _ h, b_scale _ h', mul_assoc]

theorem mul_mem_scale (h : 0 < t) (x : ℝ) :
    t*x ∈ I.scale t ↔ x ∈ I := by
  rw [mem, mem, a_scale _ h, b_scale _ h,
    mul_lt_mul_iff_right₀ h, mul_lt_mul_iff_right₀ h]

@[simp] theorem scale_one : I.scale 1 = I := by
  ext
  · rw [a_scale _ zero_lt_one, one_mul]
  · rw [b_scale _ zero_lt_one, one_mul]

open scoped Pointwise in
theorem region_scale (h : 0 < t) : (I.scale t).region = t • I.region := by
  ext x
  obtain ⟨x,rfl⟩ : ∃ y, x = t • y :=
    ⟨_,(smul_inv_smul₀ h.ne' x).symm⟩
  rw [Set.smul_mem_smul_set_iff₀ h.ne']
  exact I.mul_mem_scale h x

instance : HasSubset Band := ⟨fun I J => ∀ ⦃x : ℝ⦄, x ∈ I → x ∈ J⟩

variable {I J} {K : Band}

theorem subset_region : I ⊆ J ↔ I.region ⊆ J.region := Iff.rfl

theorem subset_iff : I ⊆ J ↔ J.a ≤ I.a ∧ I.b ≤ J.b :=
  Set.Ioo_subset_Ioo_iff I.lt

theorem Inside.subset (h : I.Inside J) : I ⊆ J :=
  subset_iff.mpr ⟨h.1.le,h.2.le⟩

theorem Inside.trans_superset (h : I.Inside J) (h' : J ⊆ K) : I.Inside K :=
  ⟨(subset_iff.mp h').1.trans_lt h.1,h.2.trans_le (subset_iff.mp h').2⟩

theorem Inside.trans_subset (h : I.Inside J) (h' : K ⊆ I) : K.Inside J :=
  ⟨h.1.trans_le (subset_iff.mp h').1,(subset_iff.mp h').2.trans_lt h.2⟩

theorem Inside.trans (h : I.Inside J) (h' : J.Inside K) : I.Inside K :=
  h.trans_superset h'.subset

theorem scale_inside_scale (h : 0 < t) :
    (I.scale t).Inside (J.scale t) ↔ I.Inside J := by
  simp [Inside, a_scale _ h, b_scale _ h, mul_lt_mul_iff_right₀ h]

theorem Inside.exists_between (h : I.Inside J) :
    ∃ K, I.Inside K ∧ K.Inside J := by
  obtain ⟨c,hc,hci⟩ := _root_.exists_between h.1
  obtain ⟨d,hid,hd⟩ := _root_.exists_between h.2
  exact ⟨⟨c,d,J.pos.trans hc,hci.trans (I.lt.trans hid)⟩,⟨hci,hid⟩,⟨hc,hd⟩⟩

theorem exists_inside {x : ℝ} (h : x ∈ I) :
    ∃ K : Band, K.Inside I ∧ x ∈ K := by
  obtain ⟨c,hc,hcx⟩ := _root_.exists_between h.1
  obtain ⟨d,hxd,hd⟩ := _root_.exists_between h.2
  exact ⟨⟨c,d,I.pos.trans hc,hcx.trans hxd⟩,⟨hc,hd⟩,hcx,hxd⟩

end OAI.NumberTheory.RankCircuits.Band
