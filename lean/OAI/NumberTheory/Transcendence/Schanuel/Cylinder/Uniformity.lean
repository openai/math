module

public import OAI.NumberTheory.Transcendence.Schanuel.Cylinder.UniformRule
public import OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Holomorphic
import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Displacement
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Truncation

/-!
# The uniform cylinder rule
-/

@[expose] public noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder.UniformRule

open Circuit CAT Presentation Leakage
open Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w}

section ThermalSystem

variable [ShearLaws] (pal : RowMaps E.cold) (M : ThermalReg w) {V : ThermalReg w}

/-- A uniform leakage bound on the boundary holds at the center.
For a normalized analytic matrix disk this bounds leakage at the identity. -/
private theorem engine_major [HasHol E]
    (f : ∀ i, ℂ → Matrix ((M ◇ V) i) ((M ◇ V) i) ℂ)
    (analytic : ∀ i, AnalyticOnNhd ℂ (f i) (Metric.closedBall 0 1))
    (moderate : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Moderate w (fun i => f i (z i)))
    (center : ∀ i, f i 0 = 1)
    (x y : C(Circle, E V)) (r : ℝ)
    (bound : ∀ (p : Circle) (z : ι → Circle), Tendsto z w.U (𝓝 p) →
      pal.modeLeak M (fun i => f i (z i)) (x p) (y p) ≤ r) :
    pal.modeLeak M (fun _ => 1) (wCenter x) (wCenter y) ≤ r := by
  let pack (u : C(Circle, E V)) : C(Circle, E (M ◇ V)) :=
    ⟨_, (isometry_pack_left (E.cold M)).continuous.comp u.continuous⟩
  have w_pack u : E.cold M ⊠ wCenter u = wCenter (pack u) := by
    simpa only [wCenter_const] using PreservesInterpolation.wMap_pack.map (ContinuousMap.const _ (E.cold M))
      u (pack u) (fun _ => rfl)
  rw [RowMaps.modeLeak, w_pack, w_pack, ← funext center]
  refine (pal.law.major f (.of_forall analytic) moderate (pack x) (pack y)
    (ContinuousMap.const _ r) (fun z p => bound p z)).trans ?_
  simp

private theorem engine_dist [TightFix E] (x y : E V) (ε : ℝ)
    (h : pal.modeLeak M (fun _ => 1) x y ≤ ε / 3)
    (g : pal.modeLeak M (fun _ => 1) y x ≤ ε / 3) :
    dist x y ≤ ε := by
  rw [← dist_pack_left (E.cold M)]
  refine (PathCalibration.dist_le_leak pal _ _).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) g).trans_eq
    (by ring)

end ThermalSystem

section Lift

variable {P : Pattern w} {B : Broadcast} {A : StateSpace}
variable {X : Type} [Alphabet X]

/-- Lift a loop to the engine, controlling both boundary and W center. -/
private theorem lift_loop (S : Transmission E P B A) (x : C(Circle, A X)) :
    ∃ xx : ℕ → C(Circle, E (P.block X)),
      UL.LimC (fun n => xx n) (fun p => S.stone 0 (x p)) ∧
      UL.Lim (fun n => wCenter (xx n)) (S.stone 0 (wCenter x)) := by
  have hw := S.wMap_stone (X := X) 0
  obtain ⟨xx, lim⟩ := UL.exists_limC ⟨_, hw.continuous.comp x.continuous⟩
  refine ⟨xx, lim, ?_⟩
  rw [hw.map x ⟨_, hw.continuous.comp x.continuous⟩ (fun _ => rfl)]
  exact lim.wCenter

variable {S : Transmission E P B A} {pal : RowMaps E.cold}
variable {D : ι → ℕ} [∀ i, NeZero (D i)]
variable {η d ε : ℝ}
variable {a b : Circle → A X} {x y : C(Circle, A X)}
variable [ShearLaws] [HasHol E]

/-- Boundary leakage of the gain targets the original samples; transfer to
lifted loops despite two ultrafilter scales. The steering at phase `p` must
work not just for cloud phases converging to `p`, but uniformly in a whole
neighborhood. Then one can vary the phase with the ancient index. -/
private theorem lift_major
    (small : 10 ^ 6 * η + 2 * d < ε / 3)
    (gain : Turn.Gain S pal D η a b)
    (hx : ∀ p, dist (x p) (a p) ≤ d * √(Real.log P.k))
    (hy : ∀ p, dist (y p) (b p) ≤ d * √(Real.log P.k))
    (xx yy : ℕ → C(Circle, E (P.block X)))
    (limx : UL.LimC (fun n => xx n) (fun p => S.stone 0 (x p)))
    (limy : UL.LimC (fun n => yy n) (fun p => S.stone 0 (y p))) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      pal.modeLeak (mode w D) (fun _ => 1) (wCenter (xx n)) (wCenter (yy n)) ≤ ε / 3 := by
  -- At each n use submean; use compactness in varying boundary point r n.
  refine Eventually.mono ?_ (fun n =>
    engine_major (V := P.block X) pal (mode w D) gain.mat gain.analytic gain.moderate gain.center
      (xx n) (yy n) (ε / 3))
  refine UL.compact_test (fun r p hr => ?_)
  have la := (S.stone 0 (a p)).lim_rep
  have lb := (S.stone 0 (b p)).lim_rep
  obtain ⟨s, hs, bound⟩ := gain.boundary p _ _ la lb
  have hstone (u v : A X) (h : dist u v ≤ d * √(Real.log P.k)) :
      dist (S.stone 0 u) (S.stone 0 v) ≤ d :=
    le_of_mul_le_mul_right ((S.dist_stone 0 u v).trans_le h) (Real.sqrt_pos.mpr P.log_pos)
  -- Cost to replace lifted states at r n by fixed sample reps at p.
  have err := ((limx hr).dist la).max ((limy hr).dist lb)
  have err' := ((err.const_mul 2).const_add (10 ^ 6 * η)).eventually_lt_const <|
    lt_of_le_of_lt (add_le_add le_rfl <| mul_le_mul_of_nonneg_left
      (max_le (hstone _ _ (hx p)) (hstone _ _ (hy p))) (by norm_num)) small
  -- r n is eventually interior to s; so cloud phases approaching r n are allowed.
  filter_upwards [bound, err', hr.eventually (eventually_eventually_nhds.mpr hs)]
    with n bn en rn z hz
  exact (pal.modeLeak_lip _ _ _ _ _ _).trans <|
    (add_le_add (bn z (hz.eventually rn)) le_rfl).trans en.le

/-- Two gains control distance between W centers. -/
private theorem centers [TightFix E]
    (small : 10 ^ 6 * η + 2 * d < ε / 3)
    (fwd : Nonempty (Turn.Gain S pal D η a b))
    (bwd : Nonempty (Turn.Gain S pal D η b a))
    (hx : ∀ p, dist (x p) (a p) ≤ d * √(Real.log P.k))
    (hy : ∀ p, dist (y p) (b p) ≤ d * √(Real.log P.k)) :
    dist (wCenter x) (wCenter y) ≤ ε * √(Real.log P.k) := by
  obtain ⟨xy⟩ := fwd
  obtain ⟨yx⟩ := bwd
  obtain ⟨xx, limx, wx⟩ := lift_loop S x
  obtain ⟨yy, limy, wy⟩ := lift_loop S y
  rw [← S.dist_stone 0]
  refine mul_le_mul_of_nonneg_right (le_of_tendsto (wx.dist wy) ?_) (Real.sqrt_nonneg _)
  filter_upwards [lift_major small xy hx hy xx yy limx limy,
    lift_major small yx hy hx yy xx limy limx] with n fw bw
  exact engine_dist pal _ _ _ _ fw bw

end Lift

section Caps

variable {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
variable {C k : ℝ} (hC : 0 < C) (hk : 0 < Real.log k)
variable (hw : width X ≤ C * Real.log k)
include hC hk hw

private theorem caps_diam [StateSpace.Facts]
    (x y : A X) (hx : StateSpace.Caps 0 1 x) (hy : StateSpace.Caps 0 1 y) :
    dist x y ≤ 4 * √C / 2 * √(Real.log k) := by
  have bd {z : A X} (hz : StateSpace.Caps 0 1 z) :
      dist z (A.anchor X 0) ≤ √C * √(Real.log k) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hk.le]
    linear_combination hz.dist_lower + hz.dist_upper + hw +
      sq_nonneg (dist z (A.anchor X 1))
  exact (dist_triangle_right _ _ (A.anchor X 0)).trans <|
    (add_le_add (bd hx) (bd hy)).trans_eq (by ring)

private theorem caps_fee [A.Buffered] {η : ℝ} (hη : 0 < η)
    (x : A X) (hx : StateSpace.Caps 0 1 x) :
    tailNorm x (A.anchor X 0) (800 * C / η * √(Real.log k)) ≤ η / 2 * √(Real.log k) := by
  have pos : 0 < 800 * C / η * √(Real.log k) := by positivity
  refine le_of_mul_le_mul_left ((hx.tailNorm_anchor_lower _).trans ?_) pos
  calc
    _ ≤ 400 * (C * Real.log k) := by linear_combination 400 * hw
    _ = _ := by field_simp; rw [Real.sq_sqrt hk.le]; ring

end Caps

/-- A state space equipped as in the theorem. -/
private inductive Equipped : StateSpace → ℝ → Prop
  | mk {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
      {B : Broadcast} {A : StateSpace} [E.Buffered] [B.Buffered] [A.Buffered]
      [HasHol E] [TightFix E] (S : Transmission E P B A) [S.Buffered] (pal : RowMaps E.cold) :
      pal.Tailed tailNorm → Equipped A P.k

theorem ExistsRule.of_estimates [ShearLaws] [StateSpace.Facts] (turn : Turn.HolomorphicGain) : ExistsRule := by
  refine ⟨Equipped, ?_, fun S _ pal => Equipped.mk S pal⟩
  intro C hC ε hε

  let η := ε / 10 ^ 8
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨ζ, hζ, supply⟩ := exists_errorBudget hη (show 0 < 800 * C / η by positivity)
  obtain ⟨τ, hτ, quotas⟩ := supply (800 * C / ζ) (by positivity) (4 * √C) (by positivity)
  obtain ⟨M, hM, make⟩ := turn τ hτ
  let d := min (τ / 4) η
  have small : 10 ^ 6 * η + 2 * d < ε / 3 := by
    have : d ≤ η := min_le_right _ _
    unfold η at this ⊢
    linarith only [this, hε]

  refine ⟨d, by unfold d; positivity, M, hM, 4, ?_⟩
  intro H hH A k _ equipped
  obtain @⟨ι, w, E, P, B, _, _, _, _, _, _, S, _, pal, tail⟩ := equipped
  intro X _ _ hw g f barrel u v hu hv h x y hx hy

  obtain ⟨n, tune⟩ := exists_tuned_dyadic w hη (show 0 < H by linarith only [hH])
  have gains := make hH quotas (show d ≤ τ / 4 from min_le_left _ _) (fun i => 2 ^ n i)
    tune S pal tail
    (caps_diam hC P.log_pos hw)
    (caps_fee hC P.log_pos hw hη)
    (caps_fee hC P.log_pos hw hζ)
    g f barrel
  exact centers small (gains u v hu hv h) (gains v u hv hu h.symm) hx.close hy.close

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder.UniformRule
