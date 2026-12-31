module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Alg
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Test
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.TestCone

/-!
# Focus a family of real probes

`M.focus p` maps block 0 of the real two-block chart test space (`Test ι`)
to block matrices over `M.Mat`, via a frame `p`. Sends every test to a
Hermitian block matrix and each standard probe square to the corresponding
block square.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Entangle
namespace ModeAlg

variable (M : ModeAlg) {ι κ : Type} [Fintype ι]
variable (p : (ι → ℝ) →ₗ[ℝ] M.Probe κ)

open Classical in
/-- Push Test forward to a ModeAlg test. -/
def focus : Test ι →ₗ[ℝ] M.Sq κ where
  toFun X := ∑ i, ∑ j, (sym X 0 i j) • M.dyad (p (Pi.single i 1)) (p (Pi.single j 1))
  map_add' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by simp [mul_smul, Finset.smul_sum]

@[simp] theorem focus_sym (X : Test ι) : M.focus p (sym X) = M.focus p X := by
  simp [focus]

@[simp] theorem focus_probe (x : ι → ℝ) : M.focus p (probe 0 x) = M.square (p x) := by
  classical
  have he : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [he, map_sum]
  apply Matrix.ext
  intro i j
  simp [focus, probe_apply, Finset.sum_apply, Finset.sum_mul_sum, Matrix.sum_apply,
    Matrix.vecMulVec_apply, mul_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

@[simp] theorem focus_probe_one (x : ι → ℝ) : M.focus p (probe 1 x) = 0 := by
  simp [focus, probe_apply]

theorem focus_mix (x y : ι → ℝ) :
    M.focus p (Entangle.mix 0 x y) =
      (2 : ℝ)⁻¹ • (M.dyad (p x) (p y) + M.dyad (p y) (p x)) := by
  simp only [mix_polar, map_smul, map_sub, focus_probe, map_add, square_add]
  congr 1
  abel

@[simp] theorem focus_mix_one (x y : ι → ℝ) :
    M.focus p (Entangle.mix 1 x y) = 0 := by
  simp [mix_polar]

open Classical in
/-- The frame covers every axis. -/
def Full : Prop := M.PD (M.focus p 1)

theorem full_iff [DecidableEq ι] :
    M.Full p ↔ M.PD (M.focus p 1) := by
  unfold Full
  congr!


variable [Finite κ]

open scoped ComplexOrder
open Matrix

theorem psd_focus {X : Test ι} (hX : X ∈ tests ι) : M.PSD (M.focus p X) := by
  rw [← M.focus_sym]
  apply tests_induction (p := fun X => M.PSD (M.focus p X)) hX
  · intro A B ha hb
    rw [map_add]
    exact Matrix.PosSemidef.add ha hb
  · intro a x
    rcases (show a = 0 ∨ a = 1 from by omega) with rfl|rfl
    · rw [M.focus_probe]
      exact Matrix.posSemidef_self_mul_conjTranspose
        (Matrix.of fun (i : κ × Fin M.n) (j : Fin M.n) => (p x i.1).val i.2 j)
    rw [M.focus_probe_one]
    exact Matrix.PosSemidef.zero

open scoped Matrix.Norms.Elementwise
open Filter Topology

variable {M} in
theorem Full.pd_focus {p : (ι → ℝ) →ₗ[ℝ] M.Probe κ} (hp : M.Full p)
    {X : Test ι} (hX : X ∈ interior (tests ι)) : M.PD (M.focus p X) := by
  classical
  have ht : Tendsto (fun t : ℝ => X - t • 1) (𝓝[>] 0) (𝓝 X) :=
    by
      have : Continuous (fun t : ℝ => X - t • 1) := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ht0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht', hm⟩ := (ht0.and
    (ht.eventually (mem_interior_iff_mem_nhds.mp hX))).exists
  rw [← sub_add_cancel X (t • 1), map_add, map_smul]
  exact Matrix.PosDef.posSemidef_add (M.psd_focus p hm)
    (Matrix.PosDef.smul hp ht')

end ModeAlg
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
