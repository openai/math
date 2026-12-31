module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngularAPI

/-!
# Infinitesimal rotations: algebra of angular equations

U12 Eq29 is the vanishing of `joint`. Its diagonal gives the
square law; pairing it against itself in reversed arguments gives
the skew and bracket conditions after using joint faithfulness of
the differentials. Conversely the angular conditions and square
law imply Eq29.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Torque

open scoped RealInnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (J : LieAlg G →ₗ[ℝ] (V →L[ℝ] V))
variable {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (LieAlg G))

def Skew := ∀ x v w, ⟪J x v,w⟫ = -⟪v,J x w⟫

def drift (v w : V) : LieAlg G :=
  ∑ i, ⟪v,J (b i) w⟫ • b i

def curl (v w : V) : LieAlg G :=
  ∑ i, ∑ j, ⟪J (b i) v,J (b j) w⟫ • ⁅b i,b j⁆

lemma drift_inner (x) (v w : V) :
    ⟪drift J b v w,x⟫ = ⟪v,J x w⟫ := by
  unfold drift
  conv_rhs => rw [← b.sum_repr' x]
  rw [sum_inner,map_sum,sum_apply,inner_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [real_inner_smul_left,map_smul,smul_apply,real_inner_smul_right,mul_comm]

lemma skew_of_drift (h : ∀ v w, drift J b v w + drift J b w v = 0) : Skew J := by
  intro x v w
  rw [real_inner_comm,← drift_inner J b,← drift_inner J b, ← inner_neg_left,
    ← eq_neg_of_add_eq_zero_left (h w v)]

variable {J}

lemma Skew.swap (h : Skew J) (v w) : drift J b w v = -drift J b v w := by
  apply ext_inner_right ℝ
  intro x
  rw [inner_neg_left,drift_inner,drift_inner,real_inner_comm,h]

lemma Skew.zero (h : Skew J) (v) : drift J b v v = 0 :=
  (smul_eq_zero.mp (show (2:ℝ) • drift J b v v = 0 by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (h.swap b v v))).resolve_left (by norm_num)

private lemma curl_inner (h : Skew J) (v w) (x) :
    ⟪curl J b v w,x⟫ =
      -⟪v,(∑ i, ∑ j, ⟪x,⁅b i,b j⁆⟫ • (J (b i) * J (b j))) w⟫ := by
  simp only [curl,sum_inner,sum_apply,inner_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left,h,real_inner_comm _ x,smul_apply,real_inner_smul_right,
    mul_apply_eq_comp]
  ring

lemma bracket_of_curl (h : Skew J) (e : ∀ v w, curl J b v w + (2:ℝ) • drift J b v w = 0)
    (x) :
    (2:ℝ) • J x = ∑ i, ∑ j, ⟪x,⁅b i,b j⁆⟫ • (J (b i) * J (b j)) := by
  refine ContinuousLinearMap.ext (fun w => ext_inner_left ℝ (fun v => ?_))
  have a := curl_inner b h v w x
  rw [eq_neg_of_add_eq_zero_left (e v w),inner_neg_left,real_inner_smul_left,
    drift_inner, neg_inj] at a
  rw [smul_apply,real_inner_smul_right,a]

lemma angular_curl (h : Angular J) (v w) :
    curl J b v w + (2:ℝ) • drift J b v w = 0 := by
  refine ext_inner_right ℝ fun x => ?_
  rw [inner_add_left,curl_inner b h.skew,← h.bracket,smul_apply,real_inner_smul_right,
    real_inner_smul_left,drift_inner,neg_add_cancel,inner_zero_left]

variable (J)
variable {n : ℕ}
local notation "R" => Matrix (Fin n) (Fin n) ℂ
variable (D : LieAlg G →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℂ)

def mixTerm (v w : V) : R :=
  ∑ i, ∑ j, ⟪J (b i) v,J (b j) w⟫ • (D (b i) * D (b j))

lemma mix_star (h : ∀ x, star (D x) = - D x) (v w) :
    star (mixTerm J b D v w) = mixTerm J b D w v := by
  unfold mixTerm
  simp only [star_sum,star_smul,star_trivial,star_mul,h,neg_mul_neg]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [real_inner_comm]

lemma mix_sub (v w) :
    mixTerm J b D v w - mixTerm J b D w v = D (curl J b v w) := by
  unfold mixTerm curl
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib,map_sum,map_smul,LieHom.map_lie]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm, ← smul_sub]
  rw [real_inner_comm]
  rfl

lemma mix_polarize (v w) :
    mixTerm J b D (v+w) (v+w) = mixTerm J b D v v + mixTerm J b D w v +
      (mixTerm J b D v w + mixTerm J b D w w) := by
  simp only [mixTerm,map_add,inner_add_right,inner_add_left,add_smul,Finset.sum_add_distrib]

variable (d : ℝ)

/-- The contraction in Eq29. -/
def joint (v w : V) : R :=
  mixTerm J b D v w + (1+d) • D (drift J b v w) + d • D (drift J b w v) +
    (d*(d+1)*⟪v,w⟫) • 1

lemma joint_swap (h : ∀ x, star (D x) = -D x) (v w) :
    joint J b D d v w - star (joint J b D d w v) =
      (1+2*d) • D (drift J b v w + drift J b w v) := by
  simp only [joint,star_add,star_smul,star_one,star_trivial,h,mix_star J b D h,map_add]
  rw [real_inner_comm]
  module

lemma joint_skew (h : Skew J) (v w) :
    joint J b D d v w = mixTerm J b D v w + D (drift J b v w) +
      (d*(d+1)*⟪v,w⟫) • 1 := by
  rw [joint,h.swap b v w,map_neg,add_smul,one_smul,smul_neg]
  abel

lemma joint_diag (h : Skew J) (v) :
    joint J b D d v v = 0 ↔
      mixTerm J b D v v = (-(d*(d+1))*‖v‖^2) • 1 := by
  rw [joint_skew J b D d h,h.zero,map_zero,add_zero, real_inner_self_eq_norm_sq,
    add_eq_zero_iff_eq_neg, neg_mul, neg_smul]

lemma joint_sub (h : Skew J) (v w) :
    joint J b D d v w - joint J b D d w v =
      D (curl J b v w + (2:ℝ) • drift J b v w) := by
  rw [joint_skew J b D d h,joint_skew J b D d h,h.swap b v w,map_neg,
    map_add, ← mix_sub,map_smul,two_smul,real_inner_comm w]
  abel

lemma joint_zero (h : Angular J)
    (sq : ∀ v, mixTerm J b D v v = (-(d*(d+1))*‖v‖^2) • 1) (v w) :
    joint J b D d v w = 0 := by
  have s : Skew J := h.skew
  have sub := joint_sub J b D d s v w
  rw [angular_curl b h,map_zero,sub_eq_zero] at sub
  have add : joint J b D d v w + joint J b D d w v = 0 := by
    have e := sq (v+w)
    rw [mix_polarize,sq v,sq w,norm_add_sq_real] at e
    rw [joint_skew J b D d s,joint_skew J b D d s,s.swap b v w,map_neg,real_inner_comm v]
    linear_combination (norm := module) e
  rw [← sub,← two_smul ℝ] at add
  exact (smul_eq_zero.mp add).resolve_left (by norm_num)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Torque
