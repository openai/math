module

public import OAI.Yamabe.TorusCap.Spectrum.Polar
public import OAI.Yamabe.TorusCap.Spectrum.BandData

namespace OAI

/-!
# Hodge block

Finite-dimensional algebra of the physical spectral projections. The kernel
of the augmented operator respects the physical summand because in solving
`B v = g u` the two sides are orthogonal.
-/

namespace Yamabe.TorusCap.Spectrum
public noncomputable section

open scoped RealInnerProductSpace

section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A symmetric map respecting the kernel commutes with kernel projection. -/
lemma comm_ker {A L : F →L[ℝ] F} (hA : A.IsSymmetric) (hL : L.IsSymmetric)
    (h : ∀ x, A x = 0 → A (L x) = 0) (x) :
    spectralProjection A {0} (L x) = L (spectralProjection A {0} x) := by
  have e y : spectralProjection A {0} (L (spectralProjection A {0} y)) = L (spectralProjection A {0} y) :=
    (spectralProjection_zero_mem hA _).mpr (h _ (apply_spectralProjection_zero hA y))
  refine ext_inner_right ℝ fun y => ?_
  rw [inner_spectralProjection, inner_move hL, ← e y, ← inner_spectralProjection, ← inner_move hL, ← inner_spectralProjection, e]

lemma nonneg {A : F →L[ℝ] F} (ha : A.IsSymmetric)
    {x} (hx : spectralProjection A (Set.Iio 0) x = 0) : 0 ≤ ⟪A x, x⟫ := by
  rw [← zero_mul (‖x‖^2), ← one_mul ⟪_, _⟫]
  apply rayleigh_bound ha
  intro v μ hv hμ
  rw [one_mul] at hμ
  rw [← spectralProjection_yes ha hv (Set.mem_Iio.mpr hμ), ← inner_spectralProjection, hx, inner_zero_left]

lemma nonpos {A : F →L[ℝ] F} (ha : A.IsSymmetric)
    {x} (hx : spectralProjection A (Set.Ioi 0) x = 0) : ⟪A x, x⟫ ≤ 0 := by
  rw [← neg_nonneg, ← zero_mul (‖x‖^2), ← neg_one_mul]
  apply rayleigh_bound ha
  intro v μ hv hμ
  rw [neg_one_mul, neg_lt_zero] at hμ
  rw [← spectralProjection_yes ha hv (Set.mem_Ioi.mpr hμ), ← inner_spectralProjection, hx, inner_zero_left]

end

variable {X T F N : Type*}
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N]

structure Slab (j : T →L[ℝ] F) (h : F →L[ℝ] T) (n : F →L[ℝ] N)
    (B : X → T →L[ℝ] T) (D : X → F →L[ℝ] F)
    (d : X → T →L[ℝ] N) (g : X → N →L[ℝ] T) : Prop where
  hj : ∀ x, h (j x) = x
  nj : ∀ x, n (j x) = 0
  split : ∀ x y, ⟪x, y⟫ = ⟪n x, n y⟫ + ⟪h x, h y⟫
  sym : ∀ t, (D t).IsSymmetric
  symB : ∀ t, (B t).IsSymmetric
  hD : ∀ t x, h (D t x) = B t (h x) - g t (n x)
  nD : ∀ t x, n (D t x) = d t (h x)
  adj : ∀ t x y, ⟪d t x, y⟫ = - ⟪x, g t y⟫
  dB : ∀ t x, d t (B t x) = 0
  Bg : ∀ t x, B t (g t x) = 0
  ker : ∀ t r x, D r x = 0 → D r (D t x) = 0

variable {j : T →L[ℝ] F} {h : F →L[ℝ] T} {n : F →L[ℝ] N}
    {B : X → T →L[ℝ] T} {D : X → F →L[ℝ] F}
    {d : X → T →L[ℝ] N} {g : X → N →L[ℝ] T}

namespace Slab

variable (p : Slab j h n B D d g)
include p

lemma ext {x y} (hn : n x = n y) (hh : h x = h y) : x = y :=
  ext_inner_right ℝ fun z => by rw [p.split x, hn, hh, ← p.split]

lemma j_left x y : ⟪j x, y⟫ = ⟪x, h y⟫ := by
  rw [p.split, p.hj, p.nj, inner_zero_left, zero_add]

lemma j_right x y : ⟪x, j y⟫ = ⟪h x, y⟫ := by
  rw [real_inner_comm, p.j_left, real_inner_comm]

lemma hDj t x : h (D t (j x)) = B t x := by
  rw [p.hD, p.hj, p.nj, map_zero, sub_zero]

lemma Dj {t x} (hd : d t x = 0) : D t (j x) = j (B t x) :=
  p.ext (by rw [p.nD, p.hj, hd, p.nj]) (by rw [p.hDj, p.hj])

lemma jh_ker (t x) (hx : D t x = 0) : D t (j (h x)) = 0 := by
  have e : B t (h x) = g t (n x) :=
    sub_eq_zero.mp (by rw [← p.hD, hx, map_zero])
  have hb : B t (h x) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), inner_move (p.symB t), e, p.Bg, inner_zero_right]
  have hd : d t (h x) = 0 := by rw [← p.nD, hx, map_zero]
  rw [p.Dj hd, hb, map_zero]

variable [FiniteDimensional ℝ F]

lemma comm_S (t r x) :
    spectralProjection (D r) {0} (D t x) = D t (spectralProjection (D r) {0} x) :=
  comm_ker (p.sym r) (p.sym t) (p.ker t r) x

lemma jh_S (t x) : spectralProjection (D t) {0} (j (h x)) = j
    (h (spectralProjection (D t) {0} x)) := by
  have symm : (j ∘L h).IsSymmetric := fun y z =>
    (p.j_left ..).trans (p.j_right ..).symm
  exact comm_ker (p.sym t) symm (p.jh_ker t) x

variable [FiniteDimensional ℝ T]

local notation:max "P" t:arg => band (B t) (D t) j h

omit p in
lemma pos (_p : Slab j h n B D d g) (t) : P t .positive = spectralProjection (B t)
    (Set.Ioi 0) := by rfl

omit p in
lemma neg (_p : Slab j h n B D d g) (t) : P t .negative = spectralProjection (B t)
    (Set.Iio 0) := by rfl

omit p in
lemma lowMode (_p : Slab j h n B D d g) (t) : P t .low = h ∘L spectralProjection (D t)
    {0} ∘L j := by rfl

omit p in
lemma longitudinal (_p : Slab j h n B D d g) (t) : P t .longitudinal = spectralProjection (B t)
    {0} - P t .low := by rfl

lemma j_lowMode (t x) : spectralProjection (D t) {0} (j x) = j (P t .low x) := by
  rw [p.lowMode]
  simpa only [ContinuousLinearMap.comp_apply, p.hj] using p.jh_S t (j x)

lemma lowMode_h (t x) : P t .low (h x) = h (spectralProjection (D t) {0} x) := by
  change h (spectralProjection (D t) {0} (j (h x))) = _
  rw [p.jh_S, p.hj]

lemma D_lowMode (t x) : D t (j (P t .low x)) = 0 := by
  rw [← p.j_lowMode, apply_spectralProjection_zero (p.sym t)]

lemma B_lowMode (t x) : B t (P t .low x) = 0 := by
  rw [← p.hDj, p.D_lowMode, map_zero]

lemma d_lowMode (t x) : d t (P t .low x) = 0 := by
  rw [← p.hj (P t .low x), ← p.nD, p.D_lowMode, map_zero]

lemma fixed (t x) : P t .low x = x ↔ D t (j x) = 0 := by
  have inj : Function.Injective j := Function.LeftInverse.injective p.hj
  rw [← inj.eq_iff, ← p.j_lowMode, spectralProjection_zero_mem (p.sym t)]

lemma lowMode_lowMode (t x) : P t .low (P t .low x) = P t .low x :=
  (p.fixed ..).mpr (p.D_lowMode t x)

lemma comm_B (t r x) : B t (P r .low x) = P r .low (B t x) := by
  rw [← p.hDj, ← p.j_lowMode, ← p.comm_S, ← p.lowMode_h, p.hDj]

lemma comm_sp (t r s x) : spectralProjection (B t) s (P r .low x) = P r .low
    (spectralProjection (B t) s x) :=
  spectralProjection_map (p.symB t) (p.symB t) _ (p.comm_B t r) s x

lemma comm_lowMode (t r x) : P t .low (P r .low x) = P r .low (P t .low x) := by
  apply Function.LeftInverse.injective p.hj
  simp only [← p.j_lowMode]
  exact spectralProjection_map (p.sym t) (p.sym t) _ (fun y => (p.comm_S t r y).symm) _ _

lemma comm (t s r x) : P t s (P r .low x) = P r .low (P t s x) := by
  cases s with
  | positive => exact p.comm_sp ..
  | negative => exact p.comm_sp ..
  | low => exact p.comm_lowMode ..
  | longitudinal => rw [p.longitudinal, sub_apply, sub_apply, map_sub, p.comm_sp, p.comm_lowMode]

lemma B_comm (t s x) : B t (P t s x) = P t s (B t x) := by
  cases s with
  | positive => exact spectralProjection_comm (p.symB t) _ _
  | negative => exact spectralProjection_comm (p.symB t) _ _
  | low => exact p.comm_B ..
  | longitudinal => rw [p.longitudinal, sub_apply, sub_apply, map_sub, spectralProjection_comm (p.symB t), p.comm_B]

lemma B_longitudinal (t x) : B t (P t .longitudinal x) = 0 := by
  rw [p.longitudinal, sub_apply, map_sub, p.B_lowMode, apply_spectralProjection_zero (p.symB t), sub_self]

lemma inner_P (t s x y) : ⟪P t s x, y⟫ = ⟪x, P t s y⟫ := by
  have hs : ⟪P t .low x, y⟫ = ⟪x, P t .low y⟫ := by
    rw [p.lowMode]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← p.j_right, inner_spectralProjection, p.j_left]
  cases s with
  | positive => exact inner_spectralProjection ..
  | negative => exact inner_spectralProjection ..
  | low => exact hs
  | longitudinal => rw [p.longitudinal, sub_apply, sub_apply, inner_sub_left, inner_sub_right, inner_spectralProjection, hs]

lemma total (t x) : P t .positive x + P t .negative x + P t .longitudinal x + P t .low x = x := by
  rw [p.longitudinal, sub_apply, add_assoc, sub_add_cancel, p.pos, p.neg, spectralProjection_pos_neg_zero (p.symB t)]

lemma longitudinal_id (t x) : P t .longitudinal (P t .longitudinal x) = P t .longitudinal x := by
  have e : P t .low (P t .longitudinal x) = 0 := by
    rw [p.longitudinal, sub_apply, map_sub, p.lowMode_lowMode, ← p.comm_sp,
      (spectralProjection_zero_mem (p.symB t) _).mpr (p.B_lowMode ..), sub_self]
  nth_rw 1 [p.longitudinal]
  rw [sub_apply, e, sub_zero, (spectralProjection_zero_mem (p.symB t) _).mpr (p.B_longitudinal ..)]

lemma idem (t s x) : P t s (P t s x) = P t s x := by
  cases s with
  | positive => exact spectralProjection_self ..
  | negative => exact spectralProjection_self ..
  | longitudinal => exact p.longitudinal_id ..
  | low => exact p.lowMode_lowMode ..

lemma orth (t s r x) : P t s (P t r x) = if s = r then P t s x else 0 := by
  by_cases e : s = r
  · subst s; rw [p.idem, ite_eq_left rfl]
  rw [ite_eq_right e]
  let y := P t r x
  have hr : P t r y = y := p.idem ..
  let slots : Finset TangentialTrace.SpectralComponent := {.positive, .negative, .longitudinal, .low}
  have mem (i) : i ∈ slots := by cases i <;> simp [slots]
  have sum : ∑ i ∈ slots.erase r, P t i y = 0 := by
    apply add_right_cancel (b := P t r y)
    rw [Finset.sum_erase_add _ _ (mem r), zero_add, hr]
    simpa [slots, add_assoc] using p.total t y
  have ip : ∑ i ∈ slots.erase r, ⟪P t i y, P t i y⟫ = 0 := by
    calc
      _ = ∑ i ∈ slots.erase r, ⟪P t i y, y⟫ :=
        Finset.sum_congr rfl fun i _ => by rw [← p.inner_P, p.idem]
      _ = _ := by rw [← sum_inner, sum, inner_zero_left]
  exact inner_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => real_inner_self_nonneg)).mp ip s
      (Finset.mem_erase.mpr ⟨e, mem s⟩))

lemma longitudinal_grad (t x) : P t .longitudinal (g t x) = g t x := by
  have e : P t .low (g t x) = 0 := by
    refine ext_inner_left ℝ fun y => ?_
    have h := p.adj t (P t .low y) x
    rw [p.d_lowMode, inner_zero_left, eq_comm, neg_eq_zero] at h
    rw [← p.inner_P, h, inner_zero_right]
  rw [p.longitudinal, sub_apply, (spectralProjection_zero_mem (p.symB t) _).mpr (p.Bg ..), e, sub_zero]

lemma d_longitudinal (t x) : d t (P t .longitudinal x) = d t x := by
  refine ext_inner_right ℝ fun y => ?_
  rw [p.adj, p.inner_P, p.longitudinal_grad, p.adj]

lemma longitudinal_zero (t x) : P t .longitudinal x = 0 ↔ d t x = 0 := by
  rw [← p.d_longitudinal]
  refine ⟨fun hl => by rw [hl, map_zero], fun hd => ?_⟩
  have hf := (p.fixed t _).mpr (by rw [p.Dj hd, p.B_longitudinal, map_zero])
  rw [p.orth, ite_eq_right (by decide)] at hf
  exact hf.symm

lemma solve {t x y} {c : ℝ} (hy : c • D t y = j x) (hx : P t .longitudinal x = x) :
    g t (-(c • n y)) = x := by
  have h := congrArg (fun z => P t .longitudinal (h z)) hy
  rw [map_smul, map_smul, p.hD, p.hj, hx, map_sub, p.longitudinal_grad,
    ← p.B_comm, p.B_longitudinal, zero_sub, smul_neg] at h
  rw [map_neg, map_smul, h]

lemma incoming_nonpos {t x} (hp : P t .positive (h x) = 0) (hl : P t .longitudinal (h x) = 0) :
    ⟪D t x, x⟫ ≤ 0 := by
  rw [p.longitudinal_zero] at hl
  have hg := p.adj t (h x) (n x)
  rw [hl, inner_zero_left, eq_comm, neg_eq_zero, real_inner_comm] at hg
  rw [p.split, p.nD, hl, inner_zero_left, zero_add, p.hD, inner_sub_left, hg, sub_zero]
  exact nonpos (p.symB t) hp

lemma pos_nonneg (t x) : 0 ≤ ⟪B t (P t .positive x), P t .positive x⟫ := by
  apply nonneg (p.symB t)
  rw [← p.neg, p.orth, ite_eq_right (by decide)]

lemma neg_nonpos (t x) : ⟪B t (P t .negative x), P t .negative x⟫ ≤ 0 := by
  apply nonpos (p.symB t)
  rw [← p.pos, p.orth, ite_eq_right (by decide)]

lemma energy {t x s} {ε δ : ℝ}
    (hs : (s = TangentialTrace.SpectralComponent.positive ∧ ε = 1) ∨ (s = TangentialTrace.SpectralComponent.negative ∧ ε = -1))
    (hx : P t s x = x)
    (gap : ∀ y (μ : ℝ), D t y = μ • y → |μ| < δ → ⟪j x, y⟫ = 0) :
    δ * ‖x‖^2 ≤ ε * ⟪B t x, x⟫ := by
  apply rayleigh_bound (p.symB t)
  intro v μ hv hμ
  rcases le_or_gt (ε * μ) 0 with hle|hgt
  · rw [← hx, p.inner_P]
    have hp : P t s v = 0 := by
      rcases hs with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
      · rw [p.pos]; exact spectralProjection_no (p.symB t) hv (by simpa using hle)
      · rw [p.neg]; exact spectralProjection_no (p.symB t) hv (by simpa using hle)
    rw [hp, inner_zero_right]
  · have ha : ε * μ = |μ| := by
      rw [← abs_of_pos hgt, abs_mul]
      rcases hs with ⟨_, rfl⟩|⟨_, rfl⟩ <;> simp
    have hd := p.dB t v
    rw [hv, map_smul, smul_eq_zero] at hd
    rw [ha] at hμ hgt
    have hj : D t (j v) = μ • j v := by
      rw [p.Dj (hd.resolve_left (abs_pos.mp hgt)), hv, map_smul]
    simpa only [p.j_left, p.hj] using gap _ μ hj hμ

end Slab
end
end Yamabe.TorusCap.Spectrum

end OAI
