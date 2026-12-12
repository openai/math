module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Parameters
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Detection
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Calibration for the modular regulator

We finish choosing parameters by finding signed periods that can be detected by
our Rankin formula, and verify the Fricke change preserves the period lattice by
actual change of variables.
-/

@[expose] public section
noncomputable section

open CongruenceSubgroup UpperHalfPlane ModularForm Filter Topology Matrix
open scoped MatrixGroups ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

/-! ### Conjugation and Fricke -/

namespace Newform

theorem eps_neg (f : Newform) : f.eps (-1) = 1 := by
  have hd := f.diamond (-1) (Gamma0_mem.mpr (by simp))
  apply smul_left_injective ℂ f.ne_zero
  have e : qsl (-1) = Zmat (-1) := by
    apply Units.ext
    rw [val_qsl, val_Z (by norm_num)]
    simp
  rw [← slash_qsl, e, slash_Z (by norm_num)] at hd
  simpa using hd.symm

open FrickeTheory GaloisTheory

variable [GaloisTheory] (f : Newform)

theorem bar_level : f.bar.level = f.level := gal_level _ f

theorem conj_w [FrickeTheory] : conj f.w = f.bar.w := by
  let u := (-1 : ZMod f.level).val
  have hu (z : ℂ) (hz : z^f.level = 1) : conjQ z = z^u := by
    change conj z = _
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz f.positive.ne')]
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_succ]
    have h : f.level ∣ u+1 := by rw [← ZMod.natCast_eq_zero_iff]; simp [u]
    rw [pow_eq_pow_mod _ hz, Nat.mod_eq_zero_of_dvd h, pow_zero]
  have e : (u : ZMod f.bar.level) = -1 := by rw [bar_level]; simp [u]
  calc
    _ = (f.bar.eps u)⁻¹ * f.bar.w := gal_w _ _ _ hu
    _ = _ := by rw [e, eps_neg, inv_one, one_mul]

theorem w_times [FrickeTheory] : f.w * f.bar.w = 1 := by
  apply smul_left_injective ℂ f.ne_zero
  have e := slash_W_twice f.positive (2:ℤ) (f : ℍ → ℂ)
  change (fricke f.level f) ∣[(2:ℤ)] W f.level = _ at e
  rw [scalar f, rat_smul_slash (pos_W f.positive)] at e
  have e' : (f.bar : ℍ → ℂ) ∣[(2:ℤ)] W f.level = (-f.bar.w) • (f : ℍ → ℂ) := by
    rw [← congrArg W f.bar_level]
    exact (scalar f.bar).trans (by rw [bar_bar])
  rw [e', smul_smul, neg_mul_neg] at e
  simpa using e

theorem conj_eichler (z : ℂ) : conj (f.eichler z) = f.bar.eichler (-conj z) := by
  simp [eichler, Complex.conj_tsum, bar_a, ← Complex.exp_conj, map_ofNat]

theorem conj_J {M : ℕ} [NeZero M] (x : ZMod M) :
    conj (f.J x) = f.bar.J (-x) := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  apply tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp (f.cusp_limit a))
  simpa [Function.comp_def, conj_eichler, neg_add, neg_div, add_comm] using f.bar.cusp_limit (M := M) (-a)

end Newform

/-! ### Lattice -/

namespace Orbit

variable (O : Orbit)

/-- Period vector; defined on all δ using the symbol. -/
def vector (δ : SL(2, ℤ)) (f : O) : ℂ := symbol δ f.val

theorem vector_eq (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 O.level) :
    O.vector γ = fun f : O => f.val.period γ :=
  funext fun f => (f.val.period_eq (by rwa [level_eq])).symm

theorem vector_mem (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 O.level) : O.vector γ ∈ O.lattice :=
  Submodule.subset_span ⟨γ, hγ, O.vector_eq γ hγ⟩

theorem vector_mul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 O.level) (δ : SL(2, ℤ)) :
    O.vector (γ*δ) = O.vector γ + O.vector δ :=
  funext fun f => (f.val.global.mul_period (invAt _) (by rwa [level_eq]) δ).trans (add_comm _ _)

theorem lattice_le (W : Submodule ℚ (O → ℂ)) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (h : ∀ γ ∈ Γ, O.vector γ ∈ W) : O.lattice ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨γ,hγ,rfl⟩
  rw [← O.vector_eq γ hγ]
  obtain ⟨n,hn,_,hg⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (show Γ.index ≠ 0 from Subgroup.index_ne_zero_of_finite) γ
  have e : O.vector (γ^n) = (n : ℚ) • O.vector γ := by
    funext f
    rw [Pi.smul_apply, Rat.smul_def, Rat.cast_natCast]
    exact f.val.global.pow_period (invAt _) (by rwa [level_eq]) n
  exact (W.smul_mem_iff (Nat.cast_ne_zero.mpr hn.ne')).mp (e ▸ h _ hg)

/-- Fricke operator linearized. -/
def flipLinear : (O → ℂ) →ₗ[ℂ] (O → ℂ) where
  toFun := O.wFlip
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

variable [GaloisTheory] [FrickeTheory]

theorem flip_mem : Set.MapsTo O.wFlip O.lattice O.lattice := by
  apply lattice_le O (O.lattice.comap (O.flipLinear.restrictScalars ℚ)) (Gamma1 O.level)
  intro γ hγ
  obtain ⟨δ,hδ,e⟩ := W_conj1 (NeZero.pos _) hγ
  change O.wFlip (O.vector γ) ∈ O.lattice
  have eq : O.wFlip (O.vector γ) = O.vector δ := by
    funext f
    rw [wFlip, vector, bar_val, ← smul_eq_mul, ← map_smul, ← FrickeTheory.scalar]
    have t := f.val.global.period_slash (invAt _) (pos_W f.val.positive)
      (show δ ∈ Gamma1 f.val.level by rwa [level_eq]) (γ := γ) (by rwa [level_eq])
    exact t
  rw [eq]
  exact O.vector_mem δ hδ

theorem flip_twice (x : O → ℂ) : O.wFlip (O.wFlip x) = x := by
  funext f
  rw [wFlip, wFlip, bar_bar, bar_val, ← mul_assoc, neg_mul_neg, Newform.w_times, one_mul]

theorem fricke_lattice : O.FrickeLattice :=
  ⟨fun f => by rw [bar_val, Newform.conj_w],
    O.flip_mem.image_subset.antisymm (fun x hx => ⟨_, O.flip_mem hx, O.flip_twice x⟩)⟩

end Orbit

/-! ### Choosing a signed period -/

namespace Orbit
variable (O : Orbit) (m : ℕ)

def signedLoop (γ : SL(2, ℤ)) (f : O) : ℂ :=
  O.vector γ f + (-1)^m * conj (O.vector γ (O.bar f))

theorem signed_ne (f : O) :
    ∃ γ ∈ Gamma1 O.level, O.signedLoop m γ f ≠ 0 := by
  by_contra! h
  let g := O.bar f
  have ti (x : O) : InvAt 2 (Gamma1 O.level) x.val :=
    by rw [← level_eq x]; exact invAt _
  apply f.val.ne_zero
  refine (detect f.val.global (g.val.global.smul ((-1)^m))
    (ti f) ((ti g).smul _) (fun γ hγ => ?_)).1
  rw [map_smul, smul_eq_mul, map_mul, map_pow, map_neg, map_one]
  exact h γ hγ

theorem signed_lower (γ : SL(2, ℤ)) (c : ℤ) (hc : (O.level : ℤ) ∣ c) :
    O.signedLoop m (lower c * γ) = O.signedLoop m γ := by
  have e : O.vector (lower c) = 0 := by
    funext f
    exact f.val.global.symbol_lower (invAt _) (lower_mem (by rwa [level_eq]))
  funext f
  rw [signedLoop, signedLoop, vector_mul O (lower_mem hc), e, zero_add]

theorem signed_ne_prime (f : O) :
    ∃ γ ∈ Gamma1 O.level, O.signedLoop m γ f ≠ 0 ∧
      ∃ q : ℕ, q.Prime ∧ γ 1 0 = (O.level : ℤ)*q := by
  obtain ⟨γ,hγ,h⟩ := O.signed_ne m f
  obtain ⟨c,e⟩ := gamma0_dvd (Gamma1_in_Gamma0 _ hγ)
  have : Fact (1 < O.level) := ⟨by have := O.level_ge_five; omega⟩
  have ha : γ 0 0 ≠ 0 := by
    intro h
    have t := ((Gamma1_mem _ _).mp hγ).1
    rw [h, Int.cast_zero] at t
    exact zero_ne_one t
  have cg : IsCoprime c (γ 0 0) := by
    refine ⟨-(γ 0 1)*O.level, γ 1 1, ?_⟩
    have d := γ.property
    rw [det_fin_two, e] at d
    linear_combination d
  obtain ⟨q,-,hp,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0
    (Int.natAbs_pos.mpr ha).ne'
    (cg.of_isCoprime_of_dvd_right (Int.natAbs_dvd.mpr dvd_rfl))
  obtain ⟨b,hb⟩ := Int.natAbs_dvd.mp (Int.modEq_iff_dvd.mp he.symm)
  refine ⟨lower (O.level*b) * γ,
    mul_mem (lower_mem (dvd_mul_right ..)) hγ, ?_, q,hp,?_⟩
  · rw [signed_lower O m γ _ (dvd_mul_right ..)]
    exact h
  · simp [mul_apply, Fin.sum_univ_two, lower_val, e, sub_eq_iff_eq_add.mp hb]
    ring

variable {M : ℕ} [NeZero M] {γ : SL(2, ℤ)}

theorem J_one (hd : O.level ∣ M) (f : O) : f.val.J (1 : ZMod M) = 0 := by
  have hd' : (f.val.level : ℤ) ∣ M := by rw [level_eq]; exact_mod_cast hd
  have t : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [← Int.cast_one, f.val.J_symbol _ (lower M),
    f.val.global.symbol_lower (invAt _) (lower_mem hd')]
  simp [lower_val, t]

theorem J_pos (hc : γ 1 0 = M) (f : O) :
    f.val.J (γ 0 0 : ZMod M) = O.vector γ f :=
  f.val.J_symbol _ γ (by
    rw [hc, Int.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))])

set_option backward.isDefEq.respectTransparency false in
theorem J_neg_vec (hγ : γ ∈ Gamma1 O.level) (hc : γ 1 0 = M) :
    (fun f : O => f.val.J (-(γ 0 0 : ZMod M))) ∈ O.lattice := by
  let δ : SL(2, ℤ) := ⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1], by
    rw [det_fin_two_of, neg_mul_neg]; exact (det_fin_two γ.val).symm.trans γ.property⟩
  have hδ : δ ∈ Gamma1 O.level := by simpa [Gamma1_mem, δ] using hγ
  suffices (fun f : O => f.val.J (-(γ 0 0 : ZMod M))) = O.vector δ from this.symm ▸ O.vector_mem δ hδ
  funext f
  rw [← Int.cast_neg]
  exact f.val.J_symbol _ δ (by simp [δ, hc, neg_div, NeZero.ne])

variable [GaloisTheory]

theorem J_neg_one (hd : O.level ∣ M) (f : O) : f.val.J (-1 : ZMod M) = 0 := by
  rw [← O.bar_bar f, O.bar_val, ← Newform.conj_J, O.J_one hd, map_zero]

theorem signed_eq (hd : O.level ∣ M) (hc : γ 1 0 = M) :
    O.signed m (γ 0 0 : ZMod M) = O.signedLoop m γ := by
  funext f
  rw [signed, O.J_one hd, O.J_neg_one hd, O.J_pos hc, signedLoop, ← O.J_pos hc (O.bar f),
    Newform.conj_J, ← bar_val, bar_bar, sub_zero, sub_zero]

theorem signed_conj (a : ZMod M) (f : O) :
    conj (O.signed m a f) = (-1)^m * O.signed m a (O.bar f) := by
  simp only [signed, bar_val, map_add, map_sub, map_mul, Newform.conj_J, map_pow, map_neg, map_one,
    neg_neg]
  rw [mul_add, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, add_comm]

theorem signed_mem (hγ : γ ∈ Gamma1 O.level) (hd : O.level ∣ M) (hc : γ 1 0 = M) :
    O.signed m (γ 0 0 : ZMod M) ∈ O.lattice := by
  convert O.lattice.add_mem (O.vector_mem γ hγ) (O.lattice.smul_mem ((-1)^m) (O.J_neg_vec hγ hc))
  funext f
  simp [signed, O.J_one hd, O.J_neg_one hd, O.J_pos hc, Rat.smul_def]

end Orbit

theorem Calibration.assemblyStep [GaloisTheory] [FrickeTheory] : Calibration := by
  intro O m
  obtain ⟨γ,hγ,hne,q,hq,e⟩ := O.signed_ne_prime m O.rep
  let M := O.level * q
  have hd : O.level ∣ M := dvd_mul_right ..
  have hM : 5 ≤ M := O.level_ge_five.trans (Nat.le_mul_of_pos_right _ hq.pos)
  have : NeZero M := ⟨by omega⟩
  have hc : γ 1 0 = M := by rw [e, Nat.cast_mul]
  have h0 : γ ∈ Gamma0 M := Gamma0_mem.mpr (by simp [hc])
  refine obtain_calibrated m O.fricke_lattice hM hq rfl ?_ ?_ (O.signed_mem m hγ hd hc)
    (O.signed_conj m _) O.rep ?_
  · exact IsUnit.of_mul_eq_one _ (gamma0_ad h0)
  · rw [ZMod.natCast_val, ZMod.cast_intCast hd]
    exact ((Gamma1_mem _ _).mp hγ).1
  · rwa [O.signed_eq m hd hc]

end OAI.NumberTheory.Transcendence.MixedTate.Modular
