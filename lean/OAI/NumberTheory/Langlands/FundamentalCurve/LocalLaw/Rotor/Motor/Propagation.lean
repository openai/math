module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Motor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RowOps

/-!
# Infinitesimal rotations: dust propagation

Central observation: at any node whose price deviation is dust,
both priced shifts at an active representation are light, and their
difference linearizes in Gram space as the price vector times a
fixed matrix. Since we have orthogonality of the two families in
Gram space, a single orthogonal projection expresses one shift from
the difference. Thus the shifts are fixed continuous linear functions
of the price vector.

The midpoint trick then proves both shifts are dust (no second
order variance calculation needed). We can propagate from the root.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Motor

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius MatInner
variable {G : Type} [Group G] [TopologicalSpace G]
variable {S : UDual G → Prop} {d : UDual G → ℝ}
variable [CompactSpace G]
variable (M : Motor S d)
variable {i j : Node S} {X : UDual G}

private theorem light_orth {Ω F : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Z : Zoom Ω} {f g : Ω → F}
    (cf : Continuous f) (cg : Continuous g)
    (l : Z.Light (fun x => f x - g x))
    (orth : ∀ n, Z.mass n (fun x => ⟪f x,g x⟫) = 0) : Z.Light f := by
  obtain ⟨a,h⟩ := l.bound
  refine ⟨cf,a,fun n => le_trans ?_ (h n)⟩
  have e : Z.energy (fun x => f x - g x) n = Z.energy f n -
      (2:ℝ) • Z.mass n (fun x => ⟪f x,g x⟫) + Z.energy g n := by
    unfold Zoom.energy
    rw [← map_smul, ← map_sub, ← map_add]
    exact congrArg (Z.mass n) (funext fun _ => norm_sub_sq_real ..)
  rw [e,orth,smul_zero,sub_zero]
  exact le_add_of_nonneg_right (Z.energy_nonneg cg n)

private def ray (i : Node S) (t : ℝ) (x : Sample S) := price (x i)^t - 1

section
omit [CompactSpace G]

private lemma ray_cont (i : Node S) (t) : Continuous (ray i t) :=
  ((price_cont.comp (continuous_apply i)).rpow_const fun x : Sample S =>
    Or.inl (band_pos (price_band (x i))).ne').sub continuous_const

private lemma ray_loc (t : ℝ) {ε : ℝ} (he : 0 < ε) (x) (hx : δ i x = 0) :
    ∀ᶠ y in 𝓝 x, ‖ray i t y - (-t)*δ i y‖ ≤ ε * ‖δ i y‖ := by
  have h : HasDerivAt (fun p : ℝ => p^t) t 1 := by
    simpa using Real.hasDerivAt_rpow_const (p := t) (Or.inl one_ne_zero)
  have l : Tendsto (fun x => price (x i)) (𝓝 x) (𝓝 1) :=
    (show price (x i) = 1 from (sub_eq_zero.mp hx).symm) ▸
      (price_cont.comp (continuous_apply i)).continuousAt.tendsto
  filter_upwards [l.eventually (h.isLittleO.def he)] with y e
  simp only [Real.one_rpow,smul_eq_mul] at e
  unfold δ dev ray
  rw [← neg_sub (price (y i)) 1,norm_neg,neg_mul_neg,mul_comm t]
  exact e

private lemma shift_sub (i : Node S) (X : UDual G) (t x) :
    shift i X t x - shift i X 0 x = ray i t x • X.ρ (gauge i x) := by
  rw [shift_zero,ray,sub_smul,one_smul]
  exact sub_sub_sub_cancel_right ..

end

private lemma ray_dust (hi : M.Z.Dust (δ i)) (t) : M.Z.Dust (ray i t) := by
  refine hi.loc (ray_cont i t) (1+‖t‖) (fun x hx => ?_)
  filter_upwards [ray_loc t zero_lt_one x hx] with y h
  have L := norm_add_le (ray i t y - (-t)*δ i y) ((-t)*δ i y)
  rw [sub_add_cancel,norm_mul,norm_neg] at L
  rw [add_mul]
  exact L.trans (add_le_add_left h _)

private lemma dust_change (hi : M.Z.Dust (δ i)) (X : UDual G) (t) :
    M.Z.Dust (fun x => shift i X t x - shift i X 0 x) :=
  (M.ray_dust hi t).dom ((shift_cont ..).sub (shift_cont ..)) ‖(1:X.Mat)‖
    (fun _ x _ => show ‖shift i X t x - shift i X 0 x‖ ≤ _ from by
      rw [shift_sub,norm_smul,norm_ρ,mul_comm])

private lemma light (hi : M.Z.Dust (δ i)) (hv : S X) (t) : M.Z.Light (shift i X t) := by
  have sub a b : M.Z.Light (fun x => shift i X a x - shift i X b x) := by
    simpa only [sub_sub_sub_cancel_right] using
      (M.dust_change hi X a).light.sub (M.dust_change hi X b).light
  have h : M.Z.Light (shift i X (1+d X)) :=
    light_orth (shift_cont ..) (shift_cont ..) (sub _ (-d X))
      (fun n => by simpa using M.ortho hv i i 1 n)
  simpa only [sub_add_cancel] using (sub t (1+d X)).add h

/-- Price vectors. -/
def v (M : Motor S d) (i) := M.Z.vec (δ i)

private lemma shift_vec (hi : M.Z.Dust (δ i)) (hv : S X) (t : ℝ) :
    M.Z.vec (shift i X t) - M.Z.vec (shift i X 0) =
      (-t) • M.Z.tens (1 : X.Mat) (M.v i) := by
  have a := M.ray_dust hi t
  have e : M.Z.vec (ray i t) = (-t) • M.v i := by
    rw [v, ← Zoom.vec_mul]
    apply Zoom.Tiny.eq
    exact hi.drop hi.light ((ray_cont i t).sub (continuous_const.mul (δ_cont i)))
      (fun ε he => ray_loc t he)
  rw [← map_smul, ← e, Zoom.tens_vec _ a.light, ← Zoom.vec_sub]
  apply Zoom.Tiny.eq
  have cg : Continuous (fun x => shift i X t x - shift i X 0 x - ray i t x • (1:X.Mat)) :=
    ((shift_cont i X t).sub (shift_cont i X 0)).sub ((ray_cont i t).smul continuous_const)
  refine a.drop (M.light hi hv 0) cg (fun ε he x hx => ?_)
  have h : ‖ray i t x‖ < ε := by simpa [hx]
  filter_upwards [(ray_cont i t).norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
  rw [shift_sub, ← smul_sub, ← shift_zero, norm_smul]
  exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)

def rightMul {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) :=
  (LinearMap.mulRight ℝ z).toContinuousLinearMap

private lemma ortho_vec (hi : M.Z.Dust (δ i)) (hj : M.Z.Dust (δ j))
    (hv : S X) (z : X.Mat) :
    ⟪M.Z.map (rightMul z) (M.Z.vec (shift i X (1+d X))),
      M.Z.vec (shift j X (-d X))⟫ = 0 := by
  have li := M.light hi hv (1+d X)
  rw [Zoom.map_vec _ li]
  exact tendsto_nhds_unique (Zoom.tendsto_inner (li.map (rightMul z)) (M.light hj hv _))
    (tendsto_const_nhds.congr (fun n => (M.ortho hv i j z n).symm))

private lemma ortho_plain (hi : M.Z.Dust (δ i)) (hj : M.Z.Dust (δ j))
    (hv : S X) :
    ⟪M.Z.vec (shift i X (1+d X)), M.Z.vec (shift j X (-d X))⟫ = 0 :=
  tendsto_nhds_unique (Zoom.tendsto_inner (M.light hi hv _) (M.light hj hv _))
    (tendsto_const_nhds.congr (fun n => by simpa using (M.ortho hv i j 1 n).symm))

private lemma projection {U W I : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A B : I → W) (v : I → U) (orth : ∀ i j, ⟪A i,B j⟫ = 0)
    (F : U →L[ℝ] W) (eq : ∀ i, A i - B i = F (v i)) :
    ∃ P : U →L[ℝ] W, ∀ i, A i = P (v i) := by
  let S : Submodule ℝ W := ⨅ i, (ℝ ∙ B i)ᗮ
  have mem x : x ∈ S ↔ ∀ i, ⟪x,B i⟫ = 0 := by
    rw [show S = ⨅ i, (ℝ ∙ B i)ᗮ from rfl,Submodule.mem_iInf]
    exact forall_congr' fun i => by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right,real_inner_comm]
  have c : IsClosed (S : Set W) := by
    rw [show (S : Set W) = {x | ∀ i, ⟪x,B i⟫ = 0} from Set.ext mem,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  have : CompleteSpace S := c.completeSpace_coe
  refine ⟨S.starProjection.comp F,fun i => ?_⟩
  have a := Submodule.starProjection_eq_self_iff.mpr ((mem _).mpr (orth i))
  have b : S.starProjection (B i) = 0 :=
    S.starProjection_apply_eq_zero_iff.mpr (fun u hu => (mem u).mp hu i)
  rw [ContinuousLinearMap.comp_apply,← eq,map_sub,a,b,sub_zero]

private lemma linear_plain (hv : S X) :
    ∃ T : M.Z.Gram ℝ →L[ℝ] M.Z.Gram X.Mat,
      ∀ i, M.Z.Dust (δ i) → M.Z.vec (shift i X 0) = T (M.v i) := by
  let I := {i : Node S // M.Z.Dust (δ i)}
  let D t (i : I) := M.Z.vec (shift i.1 X t)
  let F (t : ℝ) := (-t) • M.Z.tens (1 : X.Mat)
  have h t (i : I) : D t i - D 0 i = F t (M.v i.1) := M.shift_vec i.2 hv t
  obtain ⟨P,p⟩ := projection (D (1+d X)) (D (-d X)) (fun i => M.v i.1)
    (fun i j => M.ortho_plain i.2 j.2 hv)
    (F (1+d X) - F (-d X)) (fun i => by
      rw [sub_apply,← h _ i,← h _ i,sub_sub_sub_cancel_right])
  refine ⟨P - F (1+d X), fun i hi => ?_⟩
  let j : I := ⟨i,hi⟩
  change D 0 j = P (M.v j.1) - F _ (M.v j.1)
  rw [← p j, ← h _ j, sub_sub_cancel]

private lemma mid_dust (hi : M.Z.Dust (δ i)) : M.Z.Dust (δ (none::i)) :=
  hi.dom (δ_cont _) ‖(1/2:ℝ)‖ (fun n x hx => by
    rw [M.step i none n x hx]
    exact (norm_mul _ _).le)

private lemma mid_v (i : Node S) : (2:ℝ) • M.v (none::i) = M.v i := by
  have e : M.v (none::i) = (1/2:ℝ) • M.v i :=
    (Zoom.vec_eq (δ_cont _) (continuous_const.mul (δ_cont i)) (M.step i none)).trans
      (Zoom.vec_mul ..)
  rw [e,smul_smul]; norm_num

private lemma curvature {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (a b r : W) (ha : ‖a‖ = ‖r‖) (hb : ‖b‖ = ‖r‖) :
    ‖a-r‖^2 ≤ (4 * ‖r‖) * ‖(a-r) - (2:ℝ) • (b-r)‖ := by
  have e : ‖a+r‖^2 + ‖a-r‖^2 = (2*‖r‖)^2 := by
    rw [norm_add_sq_real,norm_sub_sq_real,ha]; ring
  have le : ‖a+r‖ ≤ 2*‖r‖ := by rw [two_mul]; exact (norm_add_le ..).trans_eq (by rw [ha])
  rw [show (a-r) - (2:ℝ) • (b-r) = a+r-(b+b) by rw [two_smul ℝ]; abel]
  calc
    _ = (2*‖r‖ + ‖a+r‖)*(2*‖r‖ - ‖a+r‖) := by linarith
    _ ≤ _ := by
      apply mul_le_mul (by linarith) ?_ (sub_nonneg.mpr le) (by positivity)
      rw [show 2*‖r‖ = ‖b+b‖ by rw [← two_smul ℝ, norm_smul,hb]; norm_num,
        norm_sub_rev]
      exact norm_sub_norm_le ..

private lemma dust_plain (hi : M.Z.Dust (δ i)) (hv : S X) :
    M.Z.Dust (shift i X 0) := by
  obtain ⟨T,e⟩ := M.linear_plain hv
  let j := none :: i
  have hj : M.Z.Dust (δ j) := M.mid_dust hi
  have l := M.light hi hv 0
  have h : M.Z.Tiny (fun x => shift i X 0 x - (2:ℝ) • shift j X 0 x) := by
    refine ⟨l.sub ((M.light hj hv 0).smul _),?_⟩
    rw [Zoom.vec_sub,Zoom.vec_smul,e i hi,e j hj, ← map_smul,
      show (2:ℝ) • M.v j = M.v i from M.mid_v i, sub_self]
  refine ⟨l,h.dom (l.cont.norm.pow 2) (4 * ‖(1 : X.Mat)‖) ?_⟩
  intro _ x _
  change |‖shift i X 0 x‖^2| ≤ _
  rw [abs_of_nonneg (sq_nonneg _),shift_zero,shift_zero]
  exact curvature _ _ _ (norm_ρ ..) (norm_ρ ..)

private lemma dust_shift' (hi : M.Z.Dust (δ i)) (hv : S X) (t) :
    M.Z.Dust (shift i X t) := by
  simpa only [sub_add_cancel] using (M.dust_change hi X t).add (M.dust_plain hi hv)

theorem dust (i : Node S) : M.Z.Dust (δ i) := by
  induction i with
  | nil => exact M.root
  | cons k i ih =>
    cases k with
    | none => exact M.mid_dust ih
    | some k =>
      exact ((M.dust_shift' ih k.active (1+d k.X)).map k.L).dom (δ_cont _) ‖M.η k‖
        (fun n x hx => by rw [M.step i _ n x hx]; exact (norm_mul _ _).le)

theorem shift_dust (hv : S X) (i t) : M.Z.Dust (shift i X t) :=
  M.dust_shift' (M.dust i) hv t

theorem shift_vector (hv : S X) (i t) :
    M.Z.vec (shift i X t) =
      M.Z.vec (shift i X 0) - t • M.Z.tens (1:X.Mat) (M.v i) := by
  rw [sub_eq_add_neg, add_comm, ← neg_smul, ← M.shift_vec (M.dust i) hv t, sub_add_cancel]

theorem plain_linear (hv : S X) :
    ∃ T : M.Z.Gram ℝ →L[ℝ] M.Z.Gram X.Mat,
      ∀ i, M.Z.vec (shift i X 0) = T (M.v i) :=
  let ⟨T,h⟩ := M.linear_plain hv
  ⟨T,fun i => h i (M.dust i)⟩

theorem orthogonal (hv : S X) (i j) (z : X.Mat) :
    ⟪M.Z.map (rightMul z) (M.Z.vec (shift i X (1+d X))),
      M.Z.vec (shift j X (-d X))⟫ = 0 :=
  M.ortho_vec (M.dust i) (M.dust j) hv z

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Motor
