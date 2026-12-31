module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Envelope

/-! Changing coordinates and scale (used both for poses and for compact places). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A scale change over a homeomorphism. -/
structure Twist (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  base : X ≃ₜ Y
  factor : X → ℝ
  continuous : Continuous factor
  pos x : 0 < factor x

/-- Change coordinates and scale. -/
def twist (b : Pattern Y) (t : Twist X Y) : Pattern X where
  carrier := t.base ⁻¹' b.carrier
  height x := t.factor x * b (t.base x)
  isCompact := t.base.isCompact_preimage.mpr b.isCompact
  nonneg x := mul_nonneg (t.pos x).le (b.nonneg _)
  upper := by
    intro x y hy
    have hb := b.upper.comp t.base.continuous
    have ht : Continuous fun x => -(y / t.factor x) :=
      (continuous_const.div t.continuous (fun _ => (t.pos _).ne')).neg
    have e (x : X) :
        (b.height ∘ t.base) x + -(y / t.factor x) < 0 ↔ t.factor x * b (t.base x) < y :=
      sub_neg.trans (lt_div_iff₀' (t.pos x))
    exact ((hb.add ht.upperSemicontinuous) x 0 ((e x).mpr hy)).mono (fun _ hh => (e _).mp hh)
  support_subset _ h := b.support_subset (right_ne_zero_of_mul h)

variable {a b : Pattern Y} (t : Twist X Y)

@[simp] theorem carrier_twist (a : Pattern Y) : (a.twist t).carrier = t.base ⁻¹' a.carrier :=
  rfl

@[simp] theorem twist_apply (a : Pattern Y) (x : X) :
    (a.twist t) x = t.factor x * a (t.base x) :=
  rfl

theorem twist_mono (h : a ≤ b) : a.twist t ≤ b.twist t :=
  ⟨preimage_mono h.1, fun x => mul_le_mul_of_nonneg_left (h.2 _) (t.pos x).le⟩

theorem Margin.twist (h : a.Margin b) : (a.twist t).Margin (b.twist t) :=
  fun _ hx => mul_lt_mul_of_pos_left (h _ hx) (t.pos _)

theorem IsCutoff.twist (h : a.IsCutoff) : (a.twist t).IsCutoff where
  continuous := t.continuous.mul (h.continuous.comp t.base.continuous)
  tsupport_eq := by
    have e : Function.support (a.twist t).height = t.base ⁻¹' Function.support a.height := by
      ext x; simp [Function.mem_support, (t.pos x).ne']
    rw [tsupport, e, ← t.base.preimage_closure, ← tsupport, h.tsupport_eq]
    rfl

theorem Envelope.twist (h : a.Envelope b) : (a.twist t).Envelope (b.twist t) :=
  ⟨h.cutoff.twist t, h.margin.twist t⟩

/-- Inverse twist. -/
def Twist.symm : Twist Y X where
  base := t.base.symm
  factor y := (t.factor (t.base.symm y))⁻¹
  continuous := (t.continuous.comp t.base.symm.continuous).inv₀ (fun _ => (t.pos _).ne')
  pos _ := inv_pos.mpr (t.pos _)

@[simp] theorem twist_symm (a : Pattern Y) : (a.twist t).twist t.symm = a := by
  refine ext' ?_ ?_
  · ext; simp [Twist.symm]
  · intro x; simp [Twist.symm, inv_mul_cancel_left₀ (t.pos _).ne']

@[simp] theorem symm_twist (a : Pattern X) : (a.twist t.symm).twist t = a := by
  refine ext' ?_ ?_
  · ext; simp [Twist.symm]
  · intro x; simp [Twist.symm, mul_inv_cancel_left₀ (t.pos _).ne']

theorem Tightens.twist {F : ℕ → Pattern Y} (h : a.Tightens F) :
    (a.twist t).Tightens (fun n => (F n).twist t) where
  envelope n := (h.envelope n).twist t
  step n := (h.step n).twist t
  cofinal U hU := by
    have hh := hU.twist t.symm
    rw [twist_symm] at hh
    rcases h.cofinal _ hh with ⟨n,hn⟩
    exact ⟨n,by simpa only [symm_twist] using hn.twist t⟩

@[simp] theorem twist_zero : twist 0 t = 0 :=
  ext' rfl fun _ => mul_zero _

theorem twist_add (a b : Pattern Y) : (a+b).twist t = a.twist t + b.twist t :=
  ext' rfl fun _ => mul_add ..

open scoped NNReal in
theorem twist_smul (r : ℝ≥0) (a : Pattern Y) : (r • a).twist t = r • a.twist t :=
  ext' rfl fun _ => mul_left_comm ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
