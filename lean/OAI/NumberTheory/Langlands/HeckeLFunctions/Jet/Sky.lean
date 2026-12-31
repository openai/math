module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.DawnLight
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Shade
public import OAI.NumberTheory.Langlands.ResolutionRegular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle

/-!
# Skyward sequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ArithmeticIntersections Arith FundamentalCurve Tower ED Filter _root_.Topology Plates
open scoped InnerProductSpace

variable [Division] {B : Base} [B.R.Compatible] {T : Tower B} {L : T.Level}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {d : ℕ}
    [Algebra K0 B.k]

abbrev upward (i : H →ₗᵢ[ℂ] L.height) := L.height.subtypeₗᵢ.comp i

structure Sky (s : ℕ → Pitch L (Stamp d)) (i : H →ₗᵢ[ℂ] L.height)
    (z : Stamp d → H) : Prop where
  rings n : (s n).Rings (-1)
  rises : Rises L (fun n => (s n).A) ((upward i).toLinearMap.comp (assign z))

lemma sky (p : Pitcher L) (i : H →ₗᵢ[ℂ] L.height) (z : Stamp d → H) :
    ∃ s, Sky s i z := by
  obtain ⟨s,h,r⟩ := p (-1) ((upward i).toLinearMap.comp (assign z))
    fun x => (i (assign z x)).prop
  exact ⟨s,h,r⟩

namespace Sky
variable {s : ℕ → Pitch L (Stamp d)} {i : H →ₗᵢ[ℂ] L.height} {z : Stamp d → H}
    (h : Sky s i z)
include h

lemma gram (x y) : Tendsto (fun n => gram (s n).A x y) atTop
    (𝓝 ⟪assign z y,assign z x⟫_ℂ) := by
  rw [← (upward i).inner_map_map]
  exact h.rises.gram x y

lemma vec (x) : Tendsto (fun n => B.heightScalar.vec (L.realDiagram (s n).A) x) atTop
    (𝓝 (upward i (assign z x))) := h.rises.vec x

private lemma vx (x) : Tendsto (fun n => ‖B.heightScalar.vec (L.realDiagram (s n).A) x‖^2)
    atTop (𝓝 (‖assign z x‖^2)) := by simpa only [LinearIsometry.norm_map] using (h.vec x).norm.pow 2

variable [L.Outlook]

private lemma gram' (x y) : Tendsto (fun n => ED.gram (L.realDiagram (s n).A) x y) atTop
    (𝓝 ⟪assign z y,assign z x⟫_ℂ) :=
  (h.gram x y).congr fun n => (Level.Outlook.gram_realize (h.rings n).horiz ..).symm

private lemma gx (x) : Tendsto (fun n => (ED.gram (L.realDiagram (s n).A) x x).re)
    atTop (𝓝 (‖assign z x‖^2)) := by
  rw [← @inner_self_eq_norm_sq ℂ]
  exact Complex.continuous_re.continuousAt.tendsto.comp (h.gram' x x)

variable [SkewAPI] {Q : QuatStr H}
    (q : B.heightScalar.skew.Fits (upward i) Q)
include q

private lemma accurate : Accurate Q (fun n => album L (s n).A) z := by
  refine ⟨h.gram',fun x y => ?_⟩
  rw [QuatStr.omega_apply, ← (upward i).inner_map_map, ← q]
  refine (((B.heightScalar.skew.J.continuous.tendsto _).comp
    (h.vec x)).inner (h.vec y) (𝕜 := ℂ)).congr_dist ?_
  have e := (((h.gx x).sub (h.vx x)).mul ((h.gx y).sub (h.vx y))).sqrt
  rw [sub_self,zero_mul,Real.sqrt_zero] at e
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) e
  rw [dist_comm,dist_eq_norm]
  exact Real.le_sqrt_of_sq_le (SkewAPI.error (Level.Outlook.ambient_valid L)
    (Level.Outlook.realize (h.rings n).horiz) x y)

theorem focus [PencilExtension.{0}] [Concentration] [Division.Laws]
    (k : Glaze B) (v : (L.horiz false).Good false)
    {b : ℕ} (a : 8 * ∑ j, ‖z j‖ ^ 2 < 16 * (b : ℝ)^2) :
    Focus (album L) Q (fun n => (s n).shot) z b := by
  let r := (L.horiz false).realize
  obtain ⟨⟨l,e⟩,t⟩ := shade_scale (Level.Outlook.ambient_valid L)
    (fun n => L.realDiagram (s n).A) _ (fun n => Level.Outlook.realize (h.rings n).horiz)
    (fun n => (r.rank_eq _).trans (h.rings n).rank) h.gx h.vx (B := b) (by
      simp_rw [assign_row]; exact a)
  let : L.H.Coherent := v.coherent
  refine ⟨fun n => lit _ k (h.rings n),h.accurate q,⟨l,e.congr fun n => ?_⟩,t.congr fun n => ?_⟩
  · exact congrArg (· / _) (r.deg_eq _)
  · let X := (s n.1).A (tollSize d n.2)
    exact congrArg (· / _) ((Bundle.capacity_eq_dPlus (r.bundle X) _).trans
      ((v.strong.dPlus X _).trans (Bundle.capacity_eq_dPlus X _).symm))

end Sky

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
