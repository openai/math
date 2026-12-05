module

public import OAI.Yamabe.Manifolds.Bundle.SobolevSpace
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Sobolev.EvalDefs
public import OAI.Yamabe.Sobolev.Modes
public import OAI.Yamabe.Manifolds.TorusCharts
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Sobolev.MixedTrace
import OAI.Yamabe.Sobolev.SobolevEmbedding
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Sobolev.LocalModes

namespace OAI

/-! # Sobolev sections on the torus = Hartley series

`torusCLE` sends a section to its series, bounded linear equivalence.
-/

noncomputable section
namespace Yamabe.Sobolev

open Manifolds

variable {ι : Type} [Fintype ι] [DimensionLEFour (ι → ℝ)]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ} [HighOrder m]

local notation "T" => UnitAddTorus ι
local notation "V" => (1 : VectorBundle T E)

private lemma hdim : Fintype.card ι ≤ 4 := by simpa using dimension_le_four (ι → ℝ)

private lemma hhigh : (Fintype.card ι : ℝ)/2 < m := by
  have h : (Fintype.card ι : ℝ) ≤ 4 := by exact_mod_cast hdim
  have h' : 16 ≤ (m : ℝ) := by exact_mod_cast high_order m
  linarith

public lemma Modes.sob_eval (a : Modes ι E m) : (V).SobolevSection m a.eval := by
  apply sob_iff.mpr
  intro x
  exact MixedRegularityWithin.of_eval (c := id) smoothAt_id (by rw [diff_id]; exact Function.surjective_id)
    (smoothWithin_const (y := a))

private lemma equivalence :
    ∃ e : (V).SobolevSections m ≃L[ℝ] Modes ι E m, ∀ u x, (e u).eval x = u x := by
  obtain ⟨L, hL⟩ := exists_modes_clm_of_mixedRegularity (c := id) (F := fun u : (V).SobolevSections m => u.val)
    hdim isCompact_univ
    (fun x _ => ⟨smoothAt_id, by rw [diff_id]; exact Function.bijective_id⟩)
    (Function.injective_id.injOn)
    (fun x _ => (sa_iff_mixedRegularity (g := @id ((V).SobolevSections m))).mp smoothAt_id x)
    (fun _ _ _ => rfl)
  have h (u : (V).SobolevSections m) (x : T) : (L u).eval x = u x := (hL x trivial).self_of_nhds u
  have hi : Function.Injective L :=
    fun f g he => HilbertSections.ext (fun x => (h f x).symm.trans (by rw [he, h]))
  have hs : Function.Surjective L :=
    fun a => ⟨⟨a.eval, a.sob_eval⟩, Modes.eval_injective hhigh (funext (h _))⟩
  exact ⟨.ofBijective L (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs), h⟩

public section

variable (ι E m) in
/-- Hartley isomorphism: section → series. -/
def torusCLE : (V).SobolevSections m ≃L[ℝ] Modes ι E m := equivalence.choose

lemma torusCLE_apply_eval (u : (V).SobolevSections m) :
    (torusCLE ι E m u).eval = u.val :=
  funext (equivalence.choose_spec u)

lemma torusCLE_symm_apply (a : Modes ι E m) (x : T) :
    (torusCLE ι E m).symm a x = a.eval x := by
  rw [← torusCLE_apply_eval, ContinuousLinearEquiv.apply_symm_apply]

lemma torusCLE_symm_single (n : ι → ℤ) (v : E) (x : T) :
    (torusCLE ι E m).symm (Modes.single n v) x = cas n x • v := by
  rw [torusCLE_symm_apply, Modes.eval_single]

lemma torusCLE_lower {l : ℕ} [HighOrder l] (hle : l ≤ m) (u : (V).SobolevSections m) :
    torusCLE ι E l ((V).lower m l u) =
      Modes.lower (Nat.cast_le.mpr hle) (torusCLE ι E m u) := by
  have h : (V).Regular ⊤ :=
    fun _ => ⟨rfl, Filter.Eventually.of_forall fun _ =>
      ⟨rfl, by unfold Bundle.SmoothFrameWithin; exact smoothWithin_const (y := 1⁻¹ * 1)⟩⟩
  apply Modes.eval_injective hhigh
  rw [Modes.eval_lower, torusCLE_apply_eval, torusCLE_apply_eval, Bundle.lower_val h hle]

lemma torusCLE_apply_coef (u : (V).SobolevSections m) :
    (torusCLE ι E m u).coef = hartleyCoefficient u.val := by
  rw [← Modes.hartleyCoefficient_eval _ hhigh, torusCLE_apply_eval]

lemma sob_torus_iff {f : T → E} :
    (V).SobolevSection m f ↔ Continuous f ∧ WeightedSquareSummable m (hartleyCoefficient f) := by
  constructor
  · intro hf
    let a := torusCLE ι E m ⟨f, hf⟩
    have he : a.eval = f := torusCLE_apply_eval _
    rw [← he, a.hartleyCoefficient_eval hhigh]
    exact ⟨a.continuous_eval hhigh, a.mem⟩
  · rintro ⟨hc, hs⟩
    rw [← eval_modeOf hhigh hc hs]
    exact Modes.sob_eval _

end
end Yamabe.Sobolev

end

end OAI
