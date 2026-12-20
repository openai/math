module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Series
public import OAI.NumberTheory.Transcendence.Exponential.ME.Ramanujan

/-!
# Differential closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm Derivative
open scoped MatrixGroups Real Manifold Topology

open OAI.NumberTheory.Transcendence.Exponential.ME EisensteinSeries

def e4 : PowerSeries ℂ := mk fun n => eisCoeff 3 240 n

def e6 : PowerSeries ℂ := mk fun n => eisCoeff 5 (-504) n

lemma shows_e2 : Shows 1 e2 E2 :=
  fun z => by simpa [e2, Modular.qmap] using Modular.sum_E2 z

lemma shows_e4 : Shows 1 e4 E₄ :=
  fun z => by simpa [e4, Modular.qmap] using Modular.sum_E4 z

lemma shows_e6 : Shows 1 e6 E₆ :=
  fun z => by simpa [e6, Modular.qmap] using Modular.sum_E6 z

lemma e4_mem_hol (N : ℕ) : e4 ∈ hol N 4 :=
  ⟨weaken E₄ (Subgroup.map_le_range ..), shows_e4⟩

lemma e6_mem_hol (N : ℕ) : e6 ∈ hol N 6 :=
  ⟨weaken E₆ (Subgroup.map_le_range ..), shows_e6⟩

lemma theta_e2 : theta e2 = (12 : ℂ)⁻¹ • (e2^2 - e4) := by
  have e : D E2 = (12 : ℂ)⁻¹ • (E2^2 - ⇑E₄) := by
    funext z
    rw [Modular.diff_E2, div_eq_inv_mul]
    rfl
  exact shows_e2.diff_one.series_unique (by
    rw [e]; exact ((shows_e2.pow 2).sub shows_e4).smul _) one_pos

lemma qm_theta_e2 (N : ℕ) : theta e2 ∈ qm N 4 := by
  rw [theta_e2]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (qm_pow (e2_mem_qm N) 2) (hol_le_qm (e4_mem_hol N)))

variable {N : ℕ} [NeZero N]

lemma serre_bounded {k : ℤ} (f : ModularForm Γ(N) k) :
    IsBoundedAtImInfty (serreDerivative k f) := by
  have hf := shows_Gamma f
  have hh : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have e : serreDerivative k f = D f + (-((k:ℂ) * 12⁻¹)) • E2 * ⇑f := by
    ext
    simp [sub_eq_add_neg, mul_assoc]
  rw [e]
  exact ((hf.diff hh).bounded hh).add
    (((shows_e2.smul _).bounded one_pos).mul (hf.bounded hh))

def serreForm {k : ℤ} (f : ModularForm Γ(N) k) : ModularForm Γ(N) (k+2) where
  toFun := serreDerivative k f
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact serreDerivative_slash_invariant (γ := γ) (ModularFormClass.holo f)
      (SlashInvariantForm.slash_action_eqn f _ ⟨γ,hγ,rfl⟩)
  holo' := serreDerivative_mdifferentiable _ (ModularFormClass.holo f)
  bdd_at_cusps' := by
    intro c hc
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range ..))).mpr
    intro γ _
    rw [serreDerivative_slash_equivariant (ModularFormClass.holo f)]
    exact serre_bounded (slashGamma f γ)

variable {w : ℕ} {s : PowerSeries ℂ}

lemma hol_serre (hs : s ∈ hol N w) :
    theta s - (((w:ℂ)*12⁻¹) • e2) * s ∈ hol N (w+2) := by
  rcases hs with ⟨f,hf⟩
  rw [mem_hol, Nat.cast_add, Nat.cast_ofNat]
  refine ⟨serreForm f, ?_⟩
  change Shows _ _ (serreDerivative ((w:ℤ) : ℂ) f)
  rw [Int.cast_natCast]
  exact hf.diff_one.sub ((shows_e2.smul _).mul hf)

lemma qm_theta (hs : s ∈ qm N w) : theta s ∈ qm N (w+2) := by
  unfold qm at hs
  induction hs using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [theta.map_smul]; exact Submodule.smul_mem _ _ a
  | mem x hx =>
    rcases hx with ⟨n,k,rfl,g,hg,rfl⟩
    induction n with
    | zero =>
      rw [pow_zero, one_mul, mul_zero, zero_add, ← sub_add_cancel (theta g) _]
      refine Submodule.add_mem _ (hol_le_qm (hol_serre hg)) ?_
      rw [add_comm]
      exact qm_mul (Submodule.smul_mem _ _ (e2_mem_qm N)) (hol_le_qm hg)
    | succ n ih =>
      rw [pow_succ', mul_assoc, theta.leibniz, smul_eq_mul, smul_eq_mul]
      apply Submodule.add_mem
      · convert qm_mul (e2_mem_qm N) ih using 2; omega
      · convert qm_mul (qm_term n hg) (qm_theta_e2 N) using 2; omega

end OAI.NumberTheory.RankCircuits.XL.Quasi
