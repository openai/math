module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted

/-!
# Changing the upper half-plane variable by N

An integral matrix γ and its attempted conjugate δ for change of variable
by N are related by `Rescale N γ δ`. Whenever δ is integral, its action
and automorphy factor are compatible with the change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open UpperHalfPlane MatrixGroups CongruenceSubgroup Filter Topology

structure Rescale (N : ℕ) (γ δ : SL(2, ℤ)) : Prop where
  a : δ 0 0 = γ 0 0
  b : δ 0 1 = N * γ 0 1
  c : N * δ 1 0 = γ 1 0
  d : δ 1 1 = γ 1 1

variable {N : ℕ} {γ δ : SL(2, ℤ)}

namespace Rescale

lemma exists_of_gamma0 (h : γ ∈ Gamma0 N) : ∃ δ, Rescale N γ δ := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨⟨!![γ 0 0, N * γ 0 1; c, γ 1 1], ?_⟩, rfl, rfl, hc.symm, rfl⟩
  refine Eq.trans ?_ γ.property
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hc]
  ring

lemma exists_of_top_right (h : (δ 0 1 : ZMod N) = 0) : ∃ γ, Rescale N γ δ := by
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
  refine ⟨⟨!![δ 0 0, b; N * δ 1 0, δ 1 1], ?_⟩, rfl, hb, rfl, rfl⟩
  refine Eq.trans ?_ δ.property
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hb]
  ring

lemma gamma0 (h : Rescale N γ δ) : γ ∈ Gamma0 N := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨_, h.c.symm⟩

lemma top_right (h : Rescale N γ δ) : (δ 0 1 : ZMod N) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨_, h.b⟩

variable [NeZero N]

lemma denom_eq (h : Rescale N γ δ) (z : ℍ) :
    denom δ (times N z) = denom γ z := by
  rw [denom_SL, denom_SL, coe_times (NeZero.pos N), h.d, ← h.c]
  push_cast
  ring

lemma smul (h : Rescale N γ δ) (z : ℍ) :
    times N (γ • z) = δ • times N z := by
  apply UpperHalfPlane.ext
  apply mul_left_cancel₀ (denom_ne_zero δ (times N z))
  rw [denom_mul δ, h.denom_eq, coe_times (NeZero.pos N), mul_left_comm,
    denom_mul γ, h.a, h.b, coe_times (NeZero.pos N)]
  push_cast
  ring

end Rescale

lemma scale_times [NeZero N] (h : γ ∈ Gamma0 N) (z : ℍ) :
    LatticeScale (stdPair (times N (γ • z))) (stdPair (times N z)) (denom γ z) := by
  obtain ⟨δ, e⟩ := Rescale.exists_of_gamma0 h
  rw [e.smul, ← e.denom_eq]
  exact std_scale _ _

open scoped Manifold

lemma analytic_times [NeZero N] (z : ℍ) :
    AnalyticAt ℂ (fun x => (times N (ofComplex x) : ℂ)) (z : ℂ) := by
  simp_rw [coe_times (NeZero.pos N)]
  exact analyticAt_const.mul (analyticAt_id.congr (eventuallyEq_coe_comp_ofComplex z.im_pos).symm)

lemma tendsto_times (N : ℕ) [NeZero N] : Tendsto (times N) atImInfty atImInfty := by
  have ht : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  refine tendsto_comap_iff.mpr ((ht.const_mul_atTop
    (show (0:ℝ) < N by exact_mod_cast NeZero.pos N)).congr (fun z => ?_))
  simp [UpperHalfPlane.im, -UpperHalfPlane.coe_im, coe_times (NeZero.pos N)]

variable [NeZero N]

lemma times_J (z : ℍ) : times N (J • z) = J • times N z := by
  apply UpperHalfPlane.ext
  simp [coe_J_smul, coe_times (NeZero.pos N)]

def divideBy (N : ℕ) (z : ℍ) : ℍ := ofComplex ((z : ℂ)/N)

lemma coe_divideBy (z : ℍ) : (divideBy N z : ℂ) = (z : ℂ)/N := by
  rw [divideBy, ofComplex_apply_of_im_pos]
  simpa using div_pos z.im_pos (Nat.cast_pos.mpr (NeZero.pos N))

lemma divideBy_times (z : ℍ) : divideBy N (times N z) = z := by
  apply UpperHalfPlane.ext
  rw [coe_divideBy, coe_times (NeZero.pos N), mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

lemma times_divideBy (z : ℍ) : times N (divideBy N z) = z := by
  apply UpperHalfPlane.ext
  rw [coe_times (NeZero.pos N), coe_divideBy, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

lemma times_bijective (N : ℕ) [NeZero N] : Function.Bijective (times N) :=
  ⟨Function.LeftInverse.injective divideBy_times, fun z => ⟨_, times_divideBy z⟩⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
