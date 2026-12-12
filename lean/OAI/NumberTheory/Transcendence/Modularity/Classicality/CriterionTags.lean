module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionWords
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.DetectionNorm

/-!
# Tagged expansions of mixed quasimodular forms

Width one condition handles support at integer indices under multiplication.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

open ModularGroup

variable {N : ℕ} [NeZero N] {d i j k : ℕ} {f g : ℍ → ℂ} {u v : Tagged}

private theorem average (hf : f ∈ pureForm N k) :
    ∃ g ∈ pureForm N k, Width 1 g ∧ ∀ n : ℕ, Q n g = Q n f := by
  let F (i : ℕ) := f ∣[(k:ℤ)] (T^i)
  let φ (z : ℍ) := T • z
  have coe (z) : (φ z : ℂ) = (z:ℂ) + 1 := by
    simpa [φ] using coe_T_zpow_smul_eq z (n := 1)
  have base : F 0 = f := by simp [F, SlashAction.slash_one]
  have last : F N = f := pure_slash_eq hf (by
    rw [← zpow_natCast, Gamma_mem, coe_T_zpow]
    simp)
  have step (i) : F (i+1) = F i ∘ φ := by
    ext z
    dsimp [F, φ]
    rw [pow_succ, SlashAction.slash_mul, SL_slash_apply]
    change F i (φ z) * denom T z ^ (-(k : ℤ)) = F i (φ z)
    have hd : denom T z = 1 := by
      rw [denom, T]
      change (↑((Int.castRingHom ℝ) 0) : ℂ) * z + ↑((Int.castRingHom ℝ) 1) = 1
      simp
    rw [hd, one_zpow, mul_one]
  have mem (i) : F i ∈ pureForm N k := pure_slash hf _
  let g := (N : ℂ)⁻¹ • ∑ i ∈ Finset.range N, F i
  have m : g ∈ pureForm N k := Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun i _ => mem i))
  refine ⟨g, m, (pure_width m).regular.width_of_period one_pos ?_, ?_⟩
  · intro z w hw
    have e := Finset.sum_range_sub (fun i => F i z) N
    simp only [last, base, step, Function.comp_apply, Finset.sum_sub_distrib, sub_self,
      sub_eq_zero] at e
    rw [show w = φ z by ext; rw [hw, coe, Nat.cast_one]]
    simp only [g, Pi.smul_apply, Finset.sum_apply, e]
  intro n
  have eq (i) : Q n (F i) = Q n f := by
    induction i with
    | zero => rw [base]
    | succ i ih =>
      rw [step, (pure_width (mem i)).regular.Q_affine 1 one_pos 1 φ
        (fun z => by rw [coe, Rat.cast_one, one_mul]), div_one, ih, Rat.cast_natCast, mul_one,
        mul_comm _ (n:ℂ), Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  simp [g, eq, NeZero.ne N]

def stamp (N : ℕ) [NeZero N] (x : ℕ) :=
  transform N (fun _ => x) ((x : ℂ)^2 • E2) id

def stampsMap (N : ℕ) [NeZero N] : (ℍ → ℂ) →ₗ[ℂ] Tagged :=
  LinearMap.pi fun x => qSeries 1 ∘ₗ stamp N x

def stampSource (N d : ℕ) [NeZero N] :=
  mixed N d ⊓ ⨅ x, Submodule.comap (stamp N x) (widthAlgebra 1).toSubmodule

def stamps (N d : ℕ) [NeZero N] : Submodule ℂ Tagged :=
  (stampSource N d).map (stampsMap N)

theorem mem_stamps : u ∈ stamps N d ↔ ∃ f ∈ mixed N d,
    (∀ x, Width 1 (stamp N x f)) ∧ ∀ x, qSeries 1 (stamp N x f) = u x := by
  simp only [stamps, Submodule.mem_map, stampSource, Submodule.mem_inf, Submodule.mem_iInf,
    Submodule.mem_comap, and_assoc]
  simp only [funext_iff (f := stampsMap N _)]
  rfl

theorem stamps_mono (h : i ≤ d) : stamps N i ≤ stamps N d :=
  Submodule.map_mono (inf_le_inf (mixed_mono h) le_rfl)

theorem stamps_mul (hu : u ∈ stamps N i) (hv : v ∈ stamps N j) :
    u * v ∈ stamps N (i+j) := by
  rw [mem_stamps] at *
  obtain ⟨f, hf, hfw, hfe⟩ := hu
  obtain ⟨g, hg, hgw, hge⟩ := hv
  have e (x) : stamp N x (f*g) = stamp N x f * stamp N x g := transform_mul _ _ _ hf hg
  refine ⟨f*g, mixed_mul hf hg, fun x => by rw [e]; exact (hfw x).mul (hgw x), fun x => ?_⟩
  rw [e, (hfw x).qSeries_mul (hgw x), hfe, hge]
  rfl

theorem stamp_le : stampSource N d ≤ mixed N d := inf_le_left

instance : Module.Finite ℂ (stampSource N d) := Submodule.finiteDimensional_of_le stamp_le

instance : Module.Finite ℂ (stamps N d) := by unfold stamps; infer_instance

theorem dim_stamps (N : ℕ) [NeZero N] :
    ∃ C : ℕ, ∀ d, Module.finrank ℂ (stamps N d) ≤ C*(d+1)^3 := by
  obtain ⟨C,h⟩ := dim_mixed N
  exact ⟨C, fun d => (Submodule.finrank_map_le ..).trans
    ((Submodule.finrank_mono stamp_le).trans (h d))⟩

theorem stamps_layer (hf : f ∈ layer (pureForm N) timesE k d) (hw : Width 1 f) :
    flag k (qSeries 1 f) ∈ stamps N k := by
  have e (x) : stamp N x f = (x : ℂ)^k • f := by
    suffices layer (pureForm N) timesE k d ≤
        (stamp N x).eqLocus ((x : ℂ)^k • LinearMap.id) from this hf
    apply layer_le
    rintro l i _ rfl g hg
    change stamp N x _ = (x : ℂ)^(l+2*i) • ((timesE^i) g)
    rw [timesE_pow, stamp, transform_gen _ _ _ hg, pow_add, pow_mul]
    ext
    simp; ring
  exact mem_stamps.mpr ⟨_, mixed_layer hf,
    fun x => by rw [e]; exact hw.smul _, fun x => by rw [e, map_smul]; rfl⟩

theorem stamps_pure (hf : f ∈ pureForm N k) (hw : Width 1 f) :
    flag k (qSeries 1 f) ∈ stamps N k := by
  refine stamps_layer (d := 1) ?_ hw
  simpa using mem_layer (E := timesE) hf rfl (show 0 < 1 by decide)

theorem stamps_one : 1 ∈ stamps N 0 := by
  convert stamps_pure (N := N) pure_one (Width.const one_pos 1) using 1
  funext x
  rw [flag, pow_zero, one_smul]
  exact ((qSeries_const _ 1).trans (map_one _)).symm

theorem stamps_e : flag 2 qe ∈ stamps N 2 := by
  refine stamps_layer (d := 2) ?_ width_E2
  simpa [timesE] using mem_layer (E := timesE) (pure_one (N := N))
    rfl (show 1 < 2 by decide)

theorem stamps_a : flag 4 qa ∈ stamps N 4 := by
  rw [← series_anA]
  exact stamps_pure (k := 4) (pure_full E₄) anA.property

theorem stamps_d : flag 12 qd ∈ stamps N 12 := by
  rw [← series_anD]
  exact stamps_pure (k := 12) (pure_full (CuspForm.discriminant :
    ModularForm 𝒮ℒ 12)) anD.property

def toCols : Tagged →ₗ[ℂ] (ℕ → ℕ → ℂ) :=
  LinearMap.pi fun x => LinearMap.pi fun n => PowerSeries.coeff n ∘ₗ LinearMap.proj x

lemma toCols_apply (u : Tagged) (x n) : toCols u x n = (u x).coeff n := rfl

theorem stamps_lift : columns N d ≤ (stamps N d).map toCols := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,j,_,hk,f,rfl⟩
  obtain ⟨g,hg,hw,h⟩ := average (k := k) (pure_mem (f : ModularForm Γ(N) k))
  have m := pure_triangle.le (mem_layer (E := diffOp) hg rfl (lt_add_one j))
  refine ⟨_, stamps_mono hk (stamps_layer m (hw.diffOp_pow j)), ?_⟩
  funext x n
  rw [toCols_apply, flag, map_smul, coeff_qSeries, Nat.cast_one, div_one,
    hw.regular.Q_diffOp_pow, h, Rat.cast_natCast, smul_eq_mul,
    ← Q_gamma, Nat.cast_mul, mul_div_cancel_right₀ _ (by simp [NeZero.ne N])]
  exact (mul_assoc ..).symm

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
