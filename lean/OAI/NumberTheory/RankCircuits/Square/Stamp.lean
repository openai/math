module
public import OAI.NumberTheory.RankCircuits.DeskTheory.Band
public import OAI.NumberTheory.RankCircuits.NSA.Scale
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

/-- Bands in this project always have two distinct endpoints.
Thickness is strictly positive and **not** quantized. -/
@[ext] structure Stamp extends Band where
  t : ℝ
  t_pos : 0 < t
  b_le : b ≤ 2*a

def Stamp.m (s : Stamp) (n : ℕ) : ℕ := ⌈n * s.t⌉₊

instance : LE Stamp := ⟨fun s v => s.toBand ⊆ v.toBand ∧ s.t ≤ v.t⟩

instance : Inhabited Stamp := ⟨⟨⟨1,2,by norm_num, by norm_num⟩, 1, by norm_num, by norm_num⟩⟩

/-- Internal band. -/
abbrev HB := Hy Band

@[internal] def HB.a (I : HB) : ℝˢ := ★(I.a)
@[internal] def HB.b (I : HB) : ℝˢ := ★(I.b)
@[internal] def HB.ell (I : HB) : ℝˢ := ★(I.ell)

instance : Membership ℝˢ HB := ⟨fun I x => ★(x ∈ I)⟩
instance : HasSubset HB := ⟨fun I J => ★(I ⊆ J)⟩

@[internal] def HB.mk (a b : ℝˢ) (ha : 0 < a) (hab : a < b) : HB := ★(Band.mk a b ha hab)
@[simp] theorem HB.a_mk (a b : ℝˢ) (ha : 0 < a) (hab : a < b) : (mk a b ha hab).a = a := by standardize; rfl
@[simp] theorem HB.b_mk (a b : ℝˢ) (ha : 0 < a) (hab : a < b) : (mk a b ha hab).b = b := by standardize; rfl

theorem HB.ext {I J : HB} (ha : I.a = J.a) (hb : I.b = J.b) : I = J := by standardize with ha hb; exact Band.ext ha hb

@[trop_trigger HB.a] theorem HB.a_pos (I : HB) : 0 < I.a := by standardize; exact I.pos
theorem HB.b_pos (I : HB) : 0 < I.b := by standardize; exact I.pos'
@[trop_trigger HB.ell] theorem HB.ell_pos (I : HB) : 0 < I.ell := by standardize; exact I.ell_pos

theorem HB.mem {I : HB} {x : ℝˢ} : x ∈ I ↔ I.a < x ∧ x < I.b := by standardize; rfl
theorem HB.subset {I J : HB} : I ⊆ J ↔ J.a ≤ I.a ∧ I.b ≤ J.b := by standardize; exact Band.subset_iff

@[trop_trigger HB.b] theorem HB.lt (I : HB) : I.a < I.b := by standardize; exact I.lt
@[internal] def HB.Apart (I J : HB) := I.b ≤ J.a ∨ J.b ≤ I.a

@[internal] def HB.scale (I : HB) (c : ℝˢ) : HB := ★(I.scale c)

/-- Slot. Symbols:
* `.I` band; `.a`,`.b` frequencies; `.ell` log-length.
* `.t` thickness (not quantized).
* `.m n` order, ceiling of n times thickness.
* `.mu` length, `.nu` horizontal length.
* `.Apart` for interiors disjoint; `≤` for thickness and band restriction.
-/
abbrev Slot := Hy Stamp

namespace Slot

@[internal] def I (s : Slot) : HB := ★(s.toBand)
@[internal] def t (s : Slot) : ℝˢ := ★(s.t)
@[trop_unfold] abbrev a (s : Slot) := s.I.a
@[trop_unfold] abbrev b (s : Slot) := s.I.b
@[trop_unfold] abbrev ell (s : Slot) := s.I.ell

@[internal,trop_unfold] def mu (s : Slot) : ℝˢ := s.t * s.ell
@[internal] def nu (s : Slot) : ℝˢ := s.t * (s.a⁻¹ - s.b⁻¹)
@[internal] def m (s : Slot) (n : ℕˢ) : ℕˢ := ★(s.m n)

instance : LE Slot := ⟨fun s v => ★(s ≤ v)⟩
@[internal] def Apart (s v : Slot) : Prop := s.I.Apart v.I

instance : Inhabited Slot := ⟨std default⟩

variable (s : Slot)

/-- Moderate slot parameters. May have tiny thickness or log-length. -/
@[trop_unfold] def Mod (g : Scale) (s : Slot) := g.Mod s.a ∧ g.Mod s.a⁻¹ ∧ g.Mod s.t

/-- Moderate with positive length in residue. -/
@[trop_unfold] def Good (g : Scale) (s : Slot) := Mod g s ∧ g.Mod s.t⁻¹ ∧ g.Mod s.ell⁻¹

/-- Scale of slot self-cost, uniformly finite even on very narrow bands. -/
@[internal] def self (s : Slot) := s.t * s.nu * hlog (2/s.ell)

@[internal] def mk (J : HB) (t : ℝˢ) (ht : 0 < t) (h : J.b ≤ 2*J.a) : Slot := ★(Stamp.mk J t ht h)

@[simp] theorem I_mk (J : HB) (t : ℝˢ) (ht : 0 < t) (h : J.b ≤ 2*J.a) : (mk J t ht h).I = J := by standardize; rfl
@[simp] theorem t_mk (J : HB) (t : ℝˢ) (ht : 0 < t) (h : J.b ≤ 2*J.a) : (mk J t ht h).t = t := by standardize; rfl

theorem ext {s u : Slot} (h : s.I = u.I) (e : s.t = u.t) : s = u := by standardize with h e; exact Stamp.ext (congrArg _ h) (congrArg _ h) e

theorem le_def (v : Slot) : s ≤ v ↔ s.I ⊆ v.I ∧ s.t ≤ v.t := by standardize; rfl

@[trop_trigger t] theorem t_pos : 0 < s.t := by standardize; exact s.t_pos
theorem a_pos : 0 < s.a := s.I.a_pos
theorem b_pos : 0 < s.b := s.I.b_pos
theorem lt : s.a < s.b := s.I.lt
theorem ell_pos : 0 < s.ell := s.I.ell_pos
theorem b_le : s.b ≤ 2*s.a := by standardize; exact s.b_le

@[trop_trigger HB.b] private theorem b_le' : s.I.b ≤ 2*s.I.a := s.b_le

@[trop_trigger HB.ell] theorem ell_lt : s.I.ell < 1 := by
  standardize
  apply (Real.log_le_log (div_pos s.pos' s.pos)
    ((div_le_iff₀ s.pos).2 s.b_le)).trans_lt
  exact (Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num)).trans_le (by norm_num)
theorem mu_pos : 0 < s.mu := by trop

theorem nu_pos : 0 < s.nu := by
  unfold nu
  exact mul_pos s.t_pos (sub_pos.mpr ((inv_lt_inv₀ s.b_pos s.a_pos).mpr s.lt))

@[trop_trigger nu] theorem nu_bounds : s.mu / s.b ≤ s.nu ∧ s.nu ≤ s.mu / s.a := by
  simp only [mu,nu,mul_div_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_left _ s.t_pos.le
    standardize
    apply (div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos s.pos' s.pos))
      s.pos'.le).trans_eq
    field_simp [s.pos'.ne',s.pos.ne']
  · apply mul_le_mul_of_nonneg_left _ s.t_pos.le
    standardize
    apply le_trans _ (div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos (div_pos s.pos' s.pos))
      s.pos.le)
    apply le_of_eq
    field_simp [s.pos'.ne',s.pos.ne']

@[trop_trigger self] theorem self_bounds :
    s.t * s.nu / 2 ≤ s.self ∧ s.self ≤ s.t * (s.t * 2 / s.a) := by
  have h : 2 < 2/s.ell := (lt_div_iff₀ s.ell_pos).2 (by trop)
  unfold self
  constructor
  · have g : 1/2 ≤ hlog (2/s.ell) := by
      standardize with h
      apply le_trans _ (Real.log_le_log (by norm_num) h.le)
      norm_num [one_div]
      simpa [show (1:ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left g (by trop)
  · apply calc
      _ ≤ s.t * s.nu * (2/s.ell) := mul_le_mul_of_nonneg_left ?_ (by trop)
      _ ≤ s.t * (s.mu / s.a) * (2/s.ell) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.nu_bounds.2 (by trop)) (by trop)
      _ = _ := ?_
    · standardize with h; exact Real.log_le_self (by linarith)
    · unfold mu; field_simp [s.ell_pos.ne']

theorem self_pos : 0 < s.self := by trop

theorem m_bounds (n : ℕˢ) : (n:ℝˢ) * s.t ≤ s.m n ∧ (s.m n : ℝˢ) < (n:ℝˢ) * s.t + 1 := by
  standardize
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg (by positivity) s.t_pos.le)⟩

end Slot
end OAI.NumberTheory.RankCircuits.Square
