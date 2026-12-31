module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Core

/-!
# Families in the tilt
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Filter

variable {p : ℕ} [Fact p.Prime]

namespace Family

variable {Y : Type} [Nonempty Y] (S : Family p Y)

def evalTilt (y : Y) : Tilt p S.R →+* Tilt p (Cp p) :=
  Tilt.map p (R.eval y) (R.continuous_eval y)

@[simp] lemma val_evalTilt (x : Tilt p S.R) (y : Y) (n : ℕ) :
    (S.evalTilt y x).val n = x.val n y := rfl

@[simp] lemma sharp_evalTilt (x : Tilt p S.R) (y : Y) :
    (S.evalTilt y x).sharp = x.sharp y := rfl

lemma norm_evalTilt (x : Tilt p S.R) (y : Y) :
    ‖S.evalTilt y x‖ ≤ ‖x‖ := by
  rw [← Tilt.norm_sharp, sharp_evalTilt, ← Tilt.norm_sharp x]
  exact R.norm_apply_le ..

lemma tilt_norm_eq (x : Tilt p S.R) : ‖x‖ = ⨆ y, ‖S.evalTilt y x‖ := by
  simp_rw [← Tilt.norm_sharp, sharp_evalTilt]
  rfl

lemma tilt_ext {a b : Tilt p S.R} (h : ∀ y, S.evalTilt y a = S.evalTilt y b) : a = b := by
  ext n y
  exact congrArg (fun x => x.val n) (h y)

/-- An element of the tilt from pointwise data. -/
def mkTilt (f : Y → Tilt p (Cp p)) (hf : ∀ n, (fun y => (f y).val n) ∈ S.sub) :
    Tilt p S.R where
  val n := ⟨_, hf n⟩
  val_pow_p _ := R.ext fun _ => Tilt.val_pow_p ..

lemma eval_mkTilt (f : Y → Tilt p (Cp p)) (hf) (y : Y) :
    S.evalTilt y (S.mkTilt f hf) = f y :=
  Tilt.ext fun _ => rfl

lemma isUnit_of_close [S.Full] (x : S.R) (a : Cp p)
    (ha : ‖x - algebraMap _ S.R a‖ < ‖a‖) : IsUnit x := by
  have h0 : a ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt ha)
  let i := algebraMap (Cp p) S.R
  let u := Units.map i.toMonoidHom (Units.mk0 a h0)
  have e : ‖((u⁻¹ : _) : S.R)‖ = ‖a‖⁻¹ := by
    dsimp only [u]
    rw [← map_inv]
    change ‖algebraMap _ S.R _‖ = _
    rw [norm_algebraMap', Units.val_inv_eq_inv_val, norm_inv]
    rfl
  have h : ‖x - (u : S.R)‖ < ‖((u⁻¹ : _) : S.R)‖⁻¹ := by rw [e, inv_inv]; exact ha
  exact ⟨Units.ofNearby u x h, rfl⟩

/-- Sharps are good. -/
def FlatGood (g : Y → (Tilt p (Cp p) →+* Tilt p (Cp p))) : Prop :=
  ∀ x, (fun y => (g y x).sharp) ∈ S.sub

variable {S} {g : Y → (Tilt p (Cp p) →+* Tilt p (Cp p))}

omit [Nonempty Y] in
lemma FlatGood.val (hg : S.FlatGood g) (x : Tilt p (Cp p)) (n : ℕ) :
    (fun y => (g y x).val n) ∈ S.sub := by
  induction n generalizing x with
  | zero => exact hg x
  | succ n ih =>
    obtain ⟨u, hu⟩ := (frobeniusEquiv _ p).surjective x
    rw [← show u ^ p = x from hu]
    simp_rw [map_pow, Tilt.val_pow, Tilt.val_pow_p]
    exact ih u

/-- Form the map to the relative tilt. -/
def FlatGood.map (hg : S.FlatGood g) : Tilt p (Cp p) →+* Tilt p S.R where
  toFun x := S.mkTilt _ (hg.val x)
  map_zero' := S.tilt_ext fun _ => by rw [eval_mkTilt, map_zero, map_zero]
  map_one' := S.tilt_ext fun _ => by rw [eval_mkTilt, map_one, map_one]
  map_add' _ _ := S.tilt_ext fun _ => by rw [eval_mkTilt, map_add, map_add,
    eval_mkTilt, eval_mkTilt]
  map_mul' _ _ := S.tilt_ext fun _ => by rw [eval_mkTilt, map_mul, map_mul,
    eval_mkTilt, eval_mkTilt]

lemma FlatGood.eval (hg : S.FlatGood g) (x : Tilt p (Cp p)) (y : Y) :
    S.evalTilt y (hg.map x) = g y x :=
  eval_mkTilt ..

lemma FlatGood.core [S.Full] (hg : S.FlatGood g) : S.core.FlatGood g := by
  intro x
  convert S.core_sharp (hg.map x) using 1
  funext y
  rw [← hg.eval, sharp_evalTilt]

lemma flatGood_of_integral [S.Full]
    (hm : ∀ x, ‖x‖ ≤ 1 → (fun y => (g y x).sharp) ∈ S.sub)
    (r : ℝ) (hr : r < (p : ℝ)⁻¹)
    (hp : ∀ y, ‖(g y (Tilt.pFlat p)).sharp - p‖ ≤ r) :
    S.FlatGood g := by
  let c : Tilt p (Cp p) := Tilt.pFlat p
  let f (x : Tilt p (Cp p)) (y : Y) := (g y x).sharp
  let C : S.R := ⟨f c, hm _ (Tilt.pFlat p).prop⟩
  have hc : IsUnit C := by
    apply S.isUnit_of_close C (p : Cp p)
    exact (R.norm_le hp).trans_lt (hr.trans_eq Core.norm_p.symm)
  intro x
  have hclt : ‖c‖ < 1 := (Tilt.norm_pFlat p).trans_lt (Core.inv_lt_one p)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hclt).mul_const ‖x‖
  rw [zero_mul] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds zero_lt_one)).exists
  have h' := hm (c^n * x) (by rw [norm_mul, norm_pow]; exact hn.le)
  obtain ⟨a, ha⟩ := (hc.pow n).exists_left_inv
  have e : f x = a.val * f (c^n * x) := by
    funext y
    rw [Pi.mul_apply]
    simp only [f, map_pow, map_mul]
    rw [← mul_assoc, show a y * ((g y c).sharp)^n = 1 from congrArg (·.val y) ha, one_mul]
  change f x ∈ _
  rw [e]
  exact S.sub.mul_mem a.property h'

end Family
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
