module

public import OAI.NumberTheory.Langlands.Arena.Envelope
public import OAI.NumberTheory.Langlands.Harmonic.CohomUnary
import OAI.NumberTheory.Langlands.HTensor.HTensorContract

/-!
# Unary polarization and tensor estimate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena
open scoped InnerProductSpace ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

def unaryHil : Hil where
  toArena := H.unary
  ip := inner ℂ
  norm_sq := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)
  symm := InnerProductSpace.conj_inner_symm
  add := InnerProductSpace.add_left
  smul := InnerProductSpace.smul_left

def unaryCrystal : H.unary.Crystal H.unaryJ H.q.top :=
  H.unaryHil.clear H.unaryJ H.q.top

section

open HTensor
open ContinuousLinearMap (compL)
variable (B : Hil)
local notation "X" => H.unary ⊗₂[ℂ] B
local notation "M" => X →L[ℂ] X →L[ℂ] X

private def pass (f : B →L[ℂ] B →L[ℂ] B) : M :=
  (amp H.unary f).bilinearComp (.id _ _) (sliceLeft H.q.aug)

private lemma pass_apply (f : B →L[ℂ] B →L[ℂ] B) (x y z w) :
    H.pass B f (x ⊗₂ₜ[ℂ] y) (z ⊗₂ₜ[ℂ] w) = (H.q.aug z • x) ⊗₂ₜ[ℂ] f y w := by
  simp [pass]

private def focusPair (f : H.unary →L[ℂ] H.unary →L[ℂ] ℂ) (v : H.unary) : M :=
  (compL ℂ _ _ _ (tmul ℂ v)).comp (contract f B.mul)

private lemma focusPair_apply (f : H.unary →L[ℂ] H.unary →L[ℂ] ℂ) (v x y z w) :
    H.focusPair B f v (x ⊗₂ₜ[ℂ] y) (z ⊗₂ₜ[ℂ] w) = (f x z • v) ⊗₂ₜ[ℂ] (y*w) := by
  simp [focusPair]

private def ampl : M :=
  (H.pass B B.mul.flip).flip + H.pass B B.mul +
    H.focusPair B (H.quat.omega.bilinearComp H.q.mid H.q.mid) H.ornt -
    H.focusPair B ((compL ℂ _ _ _ H.q.aug).comp H.unary.mul) 1

private lemma product_eq (x z : H.unary) :
    x*z = H.q.aug x • z + H.q.aug z • x +
      H.quat.omega (H.q.mid x) (H.q.mid z) • H.ornt - H.q.aug (x*z) • (1:H.unary) := by
  apply H.q.ext
  · simp [Quad.aug_mul]; ring
  · simp [Quad.mid_mul]
  · simp [H.top_mul]

private lemma ampl_apply (x y z w) :
    H.ampl B (x ⊗₂ₜ[ℂ] y) (z ⊗₂ₜ[ℂ] w) = (x*z) ⊗₂ₜ[ℂ] (y*w) := by
  rw [H.product_eq x z]
  simp [ampl,pass_apply,focusPair_apply]

lemma unary_supports : H.unaryHil.Supports :=
  fun B => ⟨H.ampl B, H.ampl_apply B⟩

end

namespace Pearl

/-- Send `1` to `c e`, fixing forms, and `e` to `-1/c`. -/
def w (c : ℂ) : H.unary →L[ℂ] H.unary :=
  (-c⁻¹) • H.unary.unitL.comp H.q.top +
    H.q.form.comp H.q.mid + c • H.q.last.comp H.q.aug

lemma w_apply (c x) :
    w H c x = (-c⁻¹ * H.q.top x) • (1:H.unary) +
      H.q.form (H.q.mid x) + c • H.q.last (H.q.aug x) := by
  simp [w,Arena.unitL_apply,mul_smul]

@[local simp] lemma w_aug (c x) : H.q.aug (w H c x) = -c⁻¹ * H.q.top x := by simp [w_apply]
@[local simp] lemma w_mid (c x) : H.q.mid (w H c x) = H.q.mid x := by simp [w_apply]
@[local simp] lemma w_top (c x) : H.q.top (w H c x) = c * H.q.aug x := by simp [w_apply]

lemma w_inv {c} (hc : c ≠ 0) (x) : w H (-c) (w H c x) = x := by
  apply H.q.ext <;> simp [← mul_assoc,hc]

def wEquiv {c : ℂ} (hc : c ≠ 0) : H.unary ≃L[ℂ] H.unary :=
  ContinuousLinearEquiv.equivOfInverse' (w H c) (w H (-c))
    (ContinuousLinearMap.ext fun x => by
      simpa using w_inv H (neg_ne_zero.mpr hc) x)
    (ContinuousLinearMap.ext fun x => by simpa using w_inv H hc x)

@[elab_as_elim]
lemma casesHomog {P : ℤ → H.unary → Prop} (d x) (hx : H.unary.gr.Homog d x)
    (aug : ∀ z : ℂ, P 0 (z • (1:H.unary)))
    (mid : ∀ u, P 1 (H.q.form u))
    (top : ∀ v, P 2 (H.q.last v))
    (zero : ∀ d, P d 0) : P d x := by
  by_cases hd : d = 0
  · subst d; rw [H.q.eq_aug hx]; exact aug _
  by_cases hd : d = 1
  · subst d; rw [H.q.eq_form hx]; exact mid _
  by_cases hd : d = 2
  · subst d; rw [H.q.eq_last hx]; exact top _
  rw [hx.zero (by rw [CGrade.mem_degrees,H.height_unary]; omega)]
  exact zero _

lemma focus : H.unary.Focus H.q.top 2 := by
  intro d x hx
  refine casesHomog H d x hx ?_ ?_ ?_ ?_ <;> simp

lemma w_reverse {d x} (hx : H.unary.gr.Homog d x) (c) :
    H.unary.gr.Homog (2-d) (w H c x) := by
  refine casesHomog H d x hx (fun z => ?_) (fun u => ?_) (fun v => ?_) (by simp)
  · rw [w_apply]
    simpa using (H.q.homog_last z).smul c
  · rw [w_apply]
    simpa using H.q.homog_form u
  · rw [w_apply]
    simpa using H.unary.homog_one.smul (-c⁻¹ * v)

lemma expo (c x) :
    H.unary.expo (H.q.last c) * x = x + H.q.aug x • H.q.last c := by
  rw [Arena.expo_sq _ (by simp [H.q.last_mul]),add_mul,one_mul,H.q.last_mul]

def weyl {c} (hc : c ≠ 0) : H.unary.Weyl 1 (H.q.last c) where
  w := wEquiv H hc
  ample := H.q.homog_last _
  reverse hx := w_reverse H hx c
  bruhat x := by
    change _ * w H (-c) (_ * x) = w H c (_ * w H (-c) x)
    rw [← map_neg,expo,expo,expo]
    apply H.q.ext <;> simp
    all_goals field_simp; ring

def s (r : ℂ) : H.unary →L[ℂ] H.unary :=
  r • H.unary.unitL.comp H.q.aug +
    H.q.form.comp H.q.mid + r⁻¹ • H.q.last.comp H.q.top

@[local simp] lemma s_aug (r x) : H.q.aug (s H r x) = r * H.q.aug x := by
  simp [s,Arena.unitL_apply]
@[local simp] lemma s_mid (r x) : H.q.mid (s H r x) = H.q.mid x := by
  simp [s,Arena.unitL_apply]
@[local simp] lemma s_top (r x) : H.q.top (s H r x) = r⁻¹ * H.q.top x := by
  simp [s,Arena.unitL_apply]

def sEquiv {r : ℂ} (hr : r ≠ 0) : H.unary ≃L[ℂ] H.unary :=
  ContinuousLinearEquiv.equivOfInverse' (s H r) (s H r⁻¹)
    (ContinuousLinearMap.ext fun _ => by apply H.q.ext <;> simp [hr])
    (ContinuousLinearMap.ext fun _ => by apply H.q.ext <;> simp [hr])

lemma polar {c : ℂ} (r : ℝ) (hr : (r:ℂ)^2 = c) {d x} (hx : H.unary.gr.Homog d x) (y) :
    H.q.top (w H c x * H.unaryJ y) = turn d * ⟪s H r y,s H r x⟫_ℂ := by
  rw [H.top_mul,w_aug,w_top,w_mid,H.aug_unaryJ,H.top_unaryJ,H.mid_unaryJ,
    H.quat.omega_apply,H.quat.inner_J,inner_conj_symm,H.inner_unary,
    s_aug,s_aug,s_mid,s_mid,s_top,s_top, ← hr, ← inv_pow]
  refine casesHomog H d x hx ?_ ?_ ?_ (by simp)
  all_goals intro; norm_num [turn,Hyper.sgn,RCLike.inner_apply]
  all_goals ring

end Pearl

/-- The polarized Weyl system on a curve factor. -/
def unaryPole {c : ℝ} (hc : 0 < c) : H.unaryCrystal.Polar 1 (H.q.last c) where
  toWeyl := Pearl.weyl H (by exact_mod_cast hc.ne')
  big := Pearl.wEquiv H (c := (c:ℂ)) (by exact_mod_cast hc.ne')
  big_i _ := rfl
  s := Pearl.sEquiv H (r := (Real.sqrt c:ℂ)) (by exact_mod_cast (Real.sqrt_pos.mpr hc).ne')
  polar hx y := Pearl.polar H _ (by exact_mod_cast Real.sq_sqrt hc.le) hx y

end OAI.NumberTheory.Langlands.Harmonic
