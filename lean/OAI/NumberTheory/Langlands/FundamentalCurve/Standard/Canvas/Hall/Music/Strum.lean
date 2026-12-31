module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Roll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Arrangement
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Dual criterion by testing steps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open CategoryTheory TimeGroup Shadow Via Forms Global Shape
open scoped InnerProductSpace

variable {k : Type} [Field k] [Points k]

namespace Hall.Music

variable {C : Canvas k} {D : C.Hall}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (M : D.Music H)
  {ι : Type} [Fintype ι] [DecidableEq ι] {S : Cof}

local notation "v" => M.v (i := mid S) trivial
local notation "pitM" => C.pit (mid S)
local notation "Y" => D.X (mid S)
local notation "X" => D.X (right S)

open scoped CStarAlgebra in
/-- Evaluate on multiplying by middle steps. -/
def strum (x : Col ι H) (z : Col ι (Y).P) : Global.Step pitM →L[ℂ] ℂ where
  toFun c := ⟪x, lines v (lines ((Y).act c) z)⟫_ℂ
  map_add' c d := by
    have e : lines ((Y).act (c+d)) z = lines ((Y).act c) z + lines ((Y).act d) z := by
      rw [map_add]
      rfl
    rw [e,map_add,inner_add_right]
  map_smul' t c := by
    have e : lines ((Y).act (t • c)) z = t • lines ((Y).act c) z := by rw [map_smul]; rfl
    rw [e,map_smul,inner_smul_right]
    rfl
  cont := by
    have : CompleteSpace (Global.Step pitM) := Steps.closed.completeSpace_coe
    let : CStarAlgebra (Global.Step pitM) := {}
    let : CStarAlgebra ((Y).P →L[ℂ] (Y).P) := {}
    have hc := AddMonoidHomClass.continuous_of_bound (Y).act 1 (fun c => by
      rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le _ c)
    refine continuous_const.inner ((lines v).continuous.comp ?_)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
      hc.clm_apply continuous_const)

omit [DecidableEq ι] in
private theorem star_mix (R : Matrix ι ι ℂ) (x y : Col ι H) :
    ⟪mix R x,y⟫_ℂ = ⟪x,mix (star R) y⟫_ℂ := by
  simp only [PiLp.inner_apply, mix_apply, sum_inner, inner_sum, Matrix.star_apply,
    inner_smul_left, inner_smul_right]
  exact Finset.sum_comm

private theorem inner_mix (R : Gauge ι ℂ) (x y : Col ι H) :
    ⟪mix R.val x,mix R.val y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [star_mix, ← mix_mul, R.property.1, mix_one]

variable {M} {ρ : C.Role (right S) ι} {x : Col ι H}

theorem Sound.deck_inner (s : M.Sound) (hx : x ∈ M.target ρ)
    {u : C.K} {y z}
    (e : lines (M.action u) y = mix (ρ (C.proj S u)).val z) :
    ⟪x,z⟫_ℂ = ⟪x,y⟫_ℂ := by
  have n (w) : ‖lines (M.action u) (w : Col ι H)‖ = ‖w‖ := by
    refine norm_lines _ _ fun _ => ?_
    rw [action, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), s.norm]
    change Real.exp 0 * _ = _
    rw [Real.exp_zero,one_mul]
  rw [← inner_mix (ρ (C.proj S u)) x z, ← hx u, ← e]
  exact LinearIsometry.inner_map_map ⟨(lines (M.action u)).toLinearMap,n⟩ x y

variable (a : D.Active) (s : M.Sound) (hx : x ∈ M.target ρ)
include a s hx

theorem strum_turn {z : Col ι (Y).P} (u : C.K) (r : C.Plan (C.loop (mid S) u))
    (e : lines (D.jump _ r).travel z = mix (ρ (C.proj S u)).val z)
    (c : Global.Step pitM) :
    M.strum x z (Steps.map (C.image _ r) c) = M.strum x z c := by
  let j := D.jump _ r
  let c' := Steps.map (C.image _ r) c
  have loc : C.image _ r = Global.loc j.f := by unfold j; rw [a.base]; rfl
  apply s.deck_inner hx (u := u)
  change lines (M.action u) (lines v (lines ((Y).act c) z)) =
    mix _ (lines v (lines ((Y).act c') z))
  rw [← lines_mix, ← lines_mix, ← e]
  refine PiLp.ext fun i => ?_
  change M.pull (C.label (C.loop (mid S) u)) (v _) = v ((Y).act c' _)
  rw [← s.natural (i := mid S) (j := mid S) trivial trivial _ r, lines_apply, (D.jump _ r).act]
  unfold c'; rw [loc]; rfl

omit a s hx [DecidableEq ι] in
theorem strum_one (z : Col ι (Y).P) : M.strum x z 1 = ⟪x, lines v z⟫_ℂ := by
  change ⟪x, lines v (lines ((Y).act 1) z)⟫_ℂ = _
  rw [map_one]; rfl

omit a s hx in
theorem unroll (x : Col ι H) (u : Gauge ι (Global.Step pitM))
    (w : (Y).P) (i : ι) (c : Global.Step pitM) :
    ⟪x i, v ((Y).act c w)⟫_ℂ =
      ∑ j, M.strum x (swing (Y).act u (PiLp.single 2 j w)) (u⁻¹.val j i * c) := by
  let d j := u⁻¹.val j i * c
  let z j := swing (Y).act u (PiLp.single 2 j w)
  change _ = ∑ j, ⟪x, lines v (lines ((Y).act (d j)) (z j))⟫_ℂ
  have e j k : z j k = (Y).act (u.val k j) w := by
    change ∑ t, alg (Y).act (u.val k t) ((PiLp.single 2 j w : Col ι (Y).P) t) = _
    rw [Finset.sum_eq_single j]
    · simp; rfl
    · intro _ _ n; simp [n]
    · simp
  have f : (∑ j, lines ((Y).act (d j)) (z j)) =
      PiLp.single 2 i ((Y).act c w) := by
    refine PiLp.ext fun k => ?_
    have h : (∑ j, d j * u.val k j) = (1 : Matrix ι ι (Global.Step pitM)) k i * c := by
      calc
        _ = (u.val * u⁻¹.val) k i * c := by
          rw [Matrix.mul_apply,Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by unfold d; rw [mul_comm _ (u.val _ _), mul_assoc]
        _ = _ := by rw [← Submonoid.coe_mul,mul_inv_cancel,Submonoid.coe_one]
    calc
      _ = (Y).act (∑ j, d j * u.val k j) w := by
        simp only [WithLp.ofLp_sum,Finset.sum_apply, lines_apply,e,map_sum,map_mul,
          sum_apply]
        rfl
      _ = _ := by rw [h]; by_cases e : k = i <;> simp [Matrix.one_apply, e]
  rw [← inner_sum, ← map_sum, f, lines_single]
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro _ _ n; simp [n]
  · simp
end Hall.Music
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
