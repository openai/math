module

import OAI.NumberTheory.Langlands.RectangularProfile
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Ribbon
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LeftMarginal

/-!
# Marginal bounds for uniform time bands

Prepared in common for the Band and Ribbon laws.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RibbonEst

open Tiles LeftMarginal Angular _root_.MeasureTheory Real Filter

variable {K : Sky} {S : Static} {F : Surface K S}

section

variable {ι : Type} [Fintype ι]

/-- Left marginal majorant. -/
structure Bound (D : ι → Shot) (X Y : Shape K) (den c : ℝ) : Prop where
  pos : 0 < den
  side : ∀ i, (D i).start = X.side
  on : ∀ i, (D i).On X Y
  bound : ∃ m, X.mass * m ≤ den * c ∧
    ∀ z, X.thick z ≠ 0 → ∑ i, ratio (D i) Y.thick z ≤ m

variable {D : ι → Shot} {X Y : Shape K} {den c c' ε : ℝ}

theorem Bound.mono (h : Bound D X Y den c) (hle : c ≤ c') :
    Bound D X Y den c' :=
  let ⟨m,hm,hm'⟩ := h.bound
  ⟨h.pos,h.side,h.on,m,hm.trans (mul_le_mul_of_nonneg_left hle h.pos.le),hm'⟩

theorem Bound.rate (h : Bound D X Y den c) (hf : F.Sound)
    {A} {x y : (F.slot X).Cut A} (hxy : x ≤ y) :
    ∑ i, (D i).area X Y / den *
      (rk ((F.left (D i) X Y).cut y) - rk ((F.left (D i) X Y).cut x))
      ≤ c * (rk y - rk x) := by
  obtain ⟨m,hm,r⟩ := h.bound
  have aed : ∀ᵐ z ∂K.κ, F.occ y z ≠ 0 → ∑ i, ratio (D i) Y.thick z ≤ m := by
    have he := hf.occ_reduce X (⊤ : F.board.Cut A)
    rw [Beam.cut_top] at he
    filter_upwards [he,hf.occ_mono (show y ≤ ⊤ from le_top)] with z e le nz
    rw [e] at le
    apply r
    intro e
    rw [e,mul_zero] at le
    exact nz (le.antisymm ((F.occ y).nonneg z))
  have b := diff_le (fun i _ => h.side i) (hf.occ_mono hxy) aed
  rw [← hf.len_eq, ← hf.len_eq, Surface.len, Surface.len, ← mul_sub] at b
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_le_iff₀ h.pos]
  refine le_trans ?_ (b.trans ?_)
  · exact Finset.sum_le_sum fun i _ => by rw [mul_sub, hf.area_left (h.on i), hf.area_left (h.on i)]
  rw [mul_right_comm X.mass, mul_comm _ den, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (rk_mono hxy))

theorem balanced (hf : F.Sound) (h : Bound D X Y den (1+ε))
    (h' : Bound (fun i => (D i).flip) Y X den (1+ε))
    (total : (1 - ε) * den ≤ ∑ i, (D i).area X Y) :
    Balanced F D X Y den ε where
  total := by rwa [← Finset.sum_div, le_div_iff₀ h.pos]
  left := h.rate hf
  right hxy := by
    refine le_trans ?_ (h'.rate hf hxy)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Shot.area_flip, Surface.left, hf.lens_flip]
    exact le_rfl

end

open TimeGroup Set
open scoped Classical
variable (r : Ribbon K) {s : Side} {b c : Band} {d : Shot}

/-- Uniform density on support. -/
def level (b : Band) : ℝ := r.D.factor * b.m / b.w

theorem pos (hb : b.Good) : 0 < level r b :=
  div_pos (mul_pos r.D.pos hb.mp) hb.wp

theorem density (hb : b.Good) (s : Side) (z : K.Z) :
    dens s (r.slot s b).thick z = if z ∈ r.support b then level r b else 0 := by
  split
  · next h =>
      cases s
      · simp [dens,r.thick_of_mem hb _ h,Band.coeff,level]
      · rw [dens,r.thick_of_mem hb _ h, ← mul_assoc, scale, ← exp_add]
        simp [Band.coeff,level]
  · next h =>
      exact (zero ..).mpr (not_ne_iff.mp (mt r.mem_support h))

theorem slot_mass (hb : b.Good) (s : Side) : (r.slot s b).mass = b.m := by
  rw [Shape.mass, r.side_slot, mass]
  have e : dens s (r.slot s b).thick = (r.support b).indicator (fun _ => level r b) :=
    funext fun _ => density r hb s _
  have hm : K.κ.real (r.support b) = b.w * r.D.factor⁻¹ := by
    change (kappa K.G).real (rect b.t (b.t+b.w) r.carrier) = _
    rw [kappa_real_rect, r.prob, add_sub_cancel_left, max_eq_left hb.wp.le]
  rw [e, integral_indicator (r.measurableSet_support b), setIntegral_const, smul_eq_mul, hm, level]
  field_simp [hb.wp.ne', r.D.pos.ne']

private theorem cmpExp {x y : ℝ} (h : x ≤ y + 1/10) : exp x ≤ 2 * exp y := by
  refine (exp_le_exp.mpr h).trans ?_
  rw [exp_add, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have e := add_one_le_exp (-(1/10))
  rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)] at e
  exact e.trans (by norm_num)

theorem slot_other (hb : b.Good) (s : Side) :
    (r.slot s b).otherMass ≤ 2 * b.other s := by
  let a := 2 * (match s with | .low => exp b.t | .high => exp (-b.t))
  have : 2 * b.other s = a * (r.slot s b).mass := by
    rw [slot_mass r hb]
    cases s <;> exact (mul_assoc ..).symm
  rw [this, Shape.otherMass, Shape.mass, r.side_slot, mass, mass, ← integral_const_mul]
  refine integral_mono (integrable ..) ((integrable ..).const_mul a) ?_
  intro z
  by_cases h : (r.slot s b).thick z = 0
  · simp [(zero _ _ _).mpr h]
  have ht := (r.mem_support h).1
  have hp := (r.slot s b).thick.nonneg z
  cases s
  · exact mul_le_mul_of_nonneg_right (cmpExp (ht.2.trans (by linarith [hb.ws]))) hp
  · change _ ≤ _ * (scale z * _)
    rw [← mul_assoc]
    refine le_mul_of_one_le_left hp ?_
    rw [← div_le_iff₀ (scale_pos _), one_div, scale, ← exp_neg]
    exact cmpExp (by linarith [ht.1])

def step (s : Side) (x : ℝ) : ℝ := match s with | .low => x | .high => -x

private theorem jump_mem (d : Shot) {z : K.Z} (hz : z.2 ∈ r.carrier) (k : K.G) :
    z * d.jump K k ∈ r.support c ↔
      z.1.toAdd + step d.start (delay d) ∈ c.times ∧ K.frob d.p ^ d.j ∈ r.D.H := by
  have h : (K.disp d.p d.j k).2 ∈ r.D.H ↔ K.frob d.p ^ d.j ∈ r.D.H := by
    change (k * _ * k⁻¹)^d.j ∈ _ ↔ _
    rw [conj_pow]
    constructor
    · intro h
      simpa [mul_assoc] using r.D.normal.conj_mem _ h k⁻¹
    · exact fun h => r.D.normal.conj_mem _ h k
  rw [r.mem_support_iff, Prod.snd_mul, r.mul_mem_iff hz, Shot.jump, step.eq_def]
  cases d.start
  · simpa [Sky.disp, delay] using and_congr
      (Iff.rfl (a := z.1.toAdd + delay d ∈ c.times)) h
  · dsimp only
    rw [Prod.snd_inv, Subgroup.inv_mem_iff, h]
    simp [Sky.disp, delay]

theorem ratio_eq (hc : c.Good) (hs : d.start = s)
    {z : K.Z} (hz : z.2 ∈ r.carrier) :
    ratio d (r.slot s.flip c).thick z = omega d *
      (if z.1.toAdd + step s (delay d) ∈ c.times ∧ K.frob d.p ^ d.j ∈ r.D.H then
        level r c else 0) := by
  subst s
  rw [omega, delay, exp_nat_mul,
    exp_log (by exact_mod_cast d.p.prop.pos : 0 < (d.p.val : ℝ))]
  refine ratio_const _ _ (fun k => ?_)
  rw [density r hc]
  exact if_congr (jump_mem r d hz k) rfl rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.RibbonEst
