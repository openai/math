module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.AbbeyLaw

/-! # Counts on parameter spaces -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

variable {ι : Type} {L : Lab ι} (V : Venue L)
variable {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℂ Z]

lemma funds_small {T : Z →ₗ[ℂ] (V.C.Obj → ℂ)} {z : ι → ℂ} {M : ℝ}
    (hM : 0 < M) (b : ∀ w, ‖w‖ ≤ 1 → V.Funds z M (T w))
    {ε : ℝ} (he : 0 < ε) {w : Z} (hw : ‖w‖ ≤ ε / M) :
    V.Funds z ε (T w) := by
  let r := ε / M
  have hr : 0 < r := div_pos he hM
  let c : ℂ := (r : ℂ)
  have nc : ‖c‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hc : c ≠ 0 := norm_pos_iff.mp (nc.symm ▸ hr)
  let a := c⁻¹ • w
  have na : ‖a‖ ≤ 1 := by
    rw [norm_smul, norm_inv, nc, inv_mul_le_iff₀ hr, mul_one]
    exact hw
  have e : T w = c • T a := by rw [← map_smul, smul_inv_smul₀ hc]
  intro x
  rw [e, Pi.smul_apply, norm_smul, nc]
  refine (mul_le_mul_of_nonneg_left (b a na x) hr.le).trans_eq ?_
  rw [← mul_assoc, div_mul_cancel₀ ε hM.ne']

lemma approx_span {T : Z →ₗ[ℂ] (V.C.Obj → ℂ)} {z : ι → ℂ} {M : ℝ}
    (hM : 0 < M) (b : ∀ w, ‖w‖ ≤ 1 → V.Funds z M (T w))
    (R : (V.C.Obj → ℂ) → Prop) {w : Z}
    (hw : w ∈ (Submodule.span ℂ {w | R (T w)}).topologicalClosure)
    (ε : ℝ) (he : 0 < ε) :
    ∃ y ∈ Submodule.span ℂ {y | R y}, V.Funds z ε (T w - y) := by
  let S := Submodule.span ℂ {w | R (T w)}
  have inc : S ≤ (Submodule.span ℂ {y | R y}).comap T :=
    Submodule.span_le.mpr (fun _ h => Submodule.subset_span h)
  have hw' : w ∈ closure (S : Set Z) := hw
  obtain ⟨x, hx, d⟩ := Metric.mem_closure_iff.mp hw' (ε / M) (div_pos he hM)
  refine ⟨T x, inc hx, ?_⟩
  rw [← map_sub]
  rw [dist_eq_norm] at d
  exact V.funds_small hM b he d.le

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture XP DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Pair.Illum

set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Reamp.{0}] [Serre.Available.{0}]

variable [Db.Law] {W : Palace S} [Abbey W]
variable {P : Pulp W} {I : Type} {U : UFrame I} {G : Face}
  {i : (P.seat.script.theme I).Pad U} {c : Seal.Mode}
variable {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℂ Z]

theorem Abbey.sing (v : P.Viable) (att : P.seat.sys.Attained) (ci : U.CI)
    (ne : G.Nonempty) (fit : (P.patch I).Fits ⊤ G P.face i)
    (T : Z →ₗ[ℂ] ((P.chapel G i c).C.Obj → ℂ))
    {z : G → ℂ} (hz : z ∈ G.cone.tube) {M : ℝ}
    (hM : 0 < M) (b : ∀ w, ‖w‖ ≤ 1 → (P.chapel G i c).Funds z M (T w))
    {w : Z} (hw : w ∈ (Submodule.span ℂ {w | P.Laud G i c (T w)}).topologicalClosure) :
    Counts (W.hall.globe P.seat.dress) U G i.data c (T w) :=
  Abbey.choir v att ci ne fit
    ⟨z, hz, (P.chapel G i c).approx_span hM b (P.Laud G i c) hw⟩

theorem Abbey.budget (v : P.Viable) (att : P.seat.sys.Attained) (ci : U.CI)
    (ne : G.Nonempty) (fit : (P.patch I).Fits ⊤ G P.face i)
    (T : Z →ₗ[ℂ] ((P.chapel G i c).C.Obj → ℂ))
    {z : G → ℂ} (hz : z ∈ G.cone.tube) {M : ℝ}
    (hM : 0 < M) (b : ∀ w, ‖w‖ ≤ 1 → (P.chapel G i c).Funds z M (T w))
    {y : G → ℂ} (hy : y ∈ G.cone.tube) :
    ∃ L : ℝ, 0 < L ∧ ∀ w, ‖w‖ ≤ 1 → (P.chapel G i c).Funds y L (T w) := by
  obtain ⟨L, hL, k⟩ := Abbey.widen (c := c) v att ci ne fit hz hy hM
  exact ⟨L, hL, fun w hw => k (b w hw)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
