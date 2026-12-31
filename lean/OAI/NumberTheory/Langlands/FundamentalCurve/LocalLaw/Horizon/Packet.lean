module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngularAPI
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Angular packets

Factoring finite-rank Gramians and changing algebras.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open scoped RealInnerProductSpace

variable {G A : Type} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Angular tuple. -/
abbrev Wheel (G V : Type) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  LieAlg G →ₗ[ℝ] (V →L[ℝ] V)

variable (r : LieAlg G →ₗ⁅ℝ⁆ LieAlg A) (J : Wheel G V)
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def turn : Wheel A V :=
  J.comp r.toLinearMap.adjoint

private lemma basis_turn (a : OrthonormalBasis ι ℝ (LieAlg G))
    (b : OrthonormalBasis κ ℝ (LieAlg A)) (L : LieAlg A →ₗ[ℝ] ℝ) :
    ∑ i, L (r (a i)) • J (a i) = ∑ k, L (b k) • turn r J (b k) := by
  have l (x) : L x = ∑ k, ⟪b k,x⟫ * L (b k) := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L (b.sum_repr' x).symm
  have j (y) : turn r J y = ∑ i, ⟪y,r (a i)⟫ • J (a i) := by
    change J (r.toLinearMap.adjoint y) = _
    rw [← a.sum_repr' (r.toLinearMap.adjoint y)]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul,real_inner_comm,LinearMap.adjoint_inner_left]
    rfl
  simp only [l (r _),Finset.sum_smul,j,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

attribute [local instance 100] LieRing.ofAssociativeRing

lemma angular_turn (h : Angular J) : Angular (turn r J) where
  skew x := h.skew _
  bracket b x := by
    let a := stdOrthonormalBasis ℝ (LieAlg G)
    change (2 : ℝ) • J (r.toLinearMap.adjoint x) = _
    rw [h.bracket a]
    have eq (u v) : ⟪r.toLinearMap.adjoint x,⁅u,v⁆⟫ = ⟪x,⁅r u,r v⁆⟫ :=
      (r.toLinearMap.adjoint_inner_left ..).trans (congrArg _ (r.map_lie ..))
    simp only [eq]
    trans ∑ i, ∑ j, ⟪x,⁅r (a i),b j⁆⟫ • (J (a i) * turn r J (b j))
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [← mul_smul_comm _ (J (a i)), ← Finset.mul_sum]
      exact congrArg _ (basis_turn r J a b
        ((innerₗ _ x).comp (LieAlgebra.ad ℝ _ (r (a i)))))
    · rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [← smul_mul_assoc, ← Finset.sum_mul]
      exact congrArg (· * _) (basis_turn r J a b
        ((innerₗ _ x).comp ((LieAlgebra.ad ℝ _).toLinearMap.flip (b i))))

/-- Finite covariance packet representing one velocity. -/
def Packet (v : V) (z : ι → LieAlg G) : Prop :=
  ∀ x y, ⟪J x v,J y v⟫ = ∑ i, ⟪x,z i⟫ * ⟪y,z i⟫

lemma exists_packet (v : V) : ∃ (n : ℕ) (z : Fin n → LieAlg G), Packet J v z := by
  let F := (ContinuousLinearMap.apply ℝ V v).toLinearMap.comp J
  let b := stdOrthonormalBasis ℝ (LinearMap.range F)
  refine ⟨_,fun i => F.rangeRestrict.adjoint (b i),fun x y => ?_⟩
  change ⟪F.rangeRestrict x,F.rangeRestrict y⟫ = _
  rw [← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.adjoint_inner_right,LinearMap.adjoint_inner_right,real_inner_comm (F.rangeRestrict y) (b i)]

variable {J} {z : ι → LieAlg G} {v : V}

lemma Packet.mute (p : Packet J v z) (x) (h : J x v = 0) (i) : ⟪x,z i⟫ = 0 := by
  have e := p x x
  rw [h,inner_zero_left] at e
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp
    e.symm i (Finset.mem_univ _))

lemma Packet.push (p : Packet J v z) : Packet (turn r J) v (fun i => r (z i)) := by
  intro x y
  unfold turn
  simp only [LinearMap.comp_apply,p _ _,LinearMap.adjoint_inner_left]
  rfl

lemma Packet.prod {B : Type} [Group B] [TopologicalSpace B]
    (s : LieAlg G →ₗ⁅ℝ⁆ LieAlg B) (p : Packet J v z) (x y) :
    ⟪turn r J x v, turn s J y v⟫ = ∑ i, ⟪x,r (z i)⟫ * ⟪y,s (z i)⟫ := by
  simp only [turn, LinearMap.comp_apply,p _ _,LinearMap.adjoint_inner_left]
  rfl

variable {M : Type} [Ring M] [Algebra ℝ M]

/-- The angular second-order matrix for one velocity. -/
def pulse (J : Wheel G V) (D : LieAlg G →ₗ⁅ℝ⁆ M) (v : V) : M :=
  let b := stdOrthonormalBasis ℝ (LieAlg G)
  ∑ i, ∑ j, ⟪J (b i) v,J (b j) v⟫ • (D (b i)*D (b j))

lemma Packet.square (p : Packet J v z) (D : LieAlg G →ₗ⁅ℝ⁆ M)
    (b : OrthonormalBasis κ ℝ (LieAlg G)) :
    ∑ i, ∑ j, ⟪J (b i) v,J (b j) v⟫ • (D (b i)*D (b j)) = ∑ i, D (z i)*D (z i) := by
  simp only [p _ _,Finset.sum_smul]
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  conv_rhs => rw [← b.sum_repr' (z i)]
  rw [map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [map_smul,map_smul,smul_mul_assoc,mul_smul_comm,smul_smul]

lemma Packet.energy (p : Packet J v z) (D : LieAlg G →ₗ⁅ℝ⁆ M) :
    pulse J D v = ∑ i, D (z i)*D (z i) :=
  p.square D _

lemma pulse_eq (J : Wheel G V) (D : LieAlg G →ₗ⁅ℝ⁆ M) (v : V)
    (b : OrthonormalBasis κ ℝ (LieAlg G)) :
    pulse J D v = ∑ i, ∑ j, ⟪J (b i) v,J (b j) v⟫ • (D (b i)*D (b j)) := by
  obtain ⟨_,_,p⟩ := exists_packet J v
  rw [p.energy,p.square]

lemma squareLaw_iff {X : UDual G} {d} : SquareLaw J X d ↔
    ∀ v, pulse J X.diff v = (-(d*(d+1))*‖v‖^2) • 1 := by
  refine ⟨fun h v => h _ v,fun h _ _ b v => ?_⟩
  rw [← pulse_eq,h]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
