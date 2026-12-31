module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Motor.Turn
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Torque

/-!
# Infinitesimal rotations: angular identities

After expanding node orthogonality, obtain Eq29 as an operator
identity in two vectors of V. Conclude all the angular laws and
the desired gear.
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

open Kernel
variable {c : Cut G}

attribute [local instance 100] LieRing.ofAssociativeRing
open Torque

private lemma extend_pair {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A B : M.V →L[ℝ] F)
    (orth : ∀ i j, ⟪A (M.seed i),B (M.seed j)⟫ = 0)
    (v w) : ⟪A v,B w⟫ = 0 := by
  refine M.induction_seed (fun v => ⟪A v,B w⟫ = 0)
    (isClosed_eq (by fun_prop) continuous_const) ?_
    (fun _ _ h k => by rw [map_add,inner_add_left,h,k,add_zero])
    (fun _ _ h => by rw [map_smul,real_inner_smul_left,h,mul_zero]) v
  intro i
  exact M.induction_seed (fun w => ⟪A (M.seed i),B w⟫ = 0)
    (isClosed_eq (by fun_prop) continuous_const) (orth i)
    (fun _ _ h k => by rw [map_add,inner_add_right,h,k,add_zero])
    (fun _ _ h => by rw [map_smul,real_inner_smul_right,h,mul_zero]) w

variable {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (LieAlg c.H)) (o : OnCut c X)

private def constPart (X : UDual G) : M.V →L[ℝ] M.Z.Gram X.Mat :=
  (M.Z.tens 1).comp M.hull.subtypeL

private def spin : M.V →L[ℝ] M.Z.Gram X.Mat :=
  ∑ i, (M.Z.tens (o.diff (b i))).comp (M.hull.subtypeL.comp (M.turn c (b i)))

private lemma spin_apply (v) :
    M.spin b o v = ∑ i, M.Z.tens (o.diff (b i)) (M.turn c (b i) v).val := by
  rw [spin,sum_apply]
  rfl

private def rot (t : ℝ) : M.V →L[ℝ] M.Z.Gram X.Mat :=
  M.spin b o - t • M.constPart X

private lemma seed_eq (hc : c.Detected S) (hv : S X) (t i) :
    M.rot b o t (M.seed i) = M.Z.vec (shift i X t) := by
  rw [M.shift_vector hv,M.expand hc b o,← M.spin_apply]
  rfl

-- Explicit X argument to pin matrix size.
variable (X) in
private def rig (z : X.Mat) := M.Z.map (rightMul z)

private lemma tens_pair (a b z : X.Mat) (v w : M.V) :
    ⟪M.rig X z (M.Z.tens a v.val),M.Z.tens b w.val⟫ =
      ⟪z,⟪v,w⟫ • (star a * b)⟫ := by
  rw [rig, Zoom.map_tens, Zoom.inner_tens, real_inner_smul_right]
  change ⟪v,w⟫ * ⟪a*z,b⟫ = _
  rw [MatInner.inner_mul]

private lemma pair_ss (z) (v w) :
    ⟪M.rig X z (M.spin b o v),M.spin b o w⟫ =
      -⟪z,mixTerm (M.turn c) b o.diff v w⟫ := by
  rw [spin_apply,spin_apply,map_sum,sum_inner]
  simp only [inner_sum,M.tens_pair,o.skew,neg_mul,smul_neg,inner_neg_right,mixTerm,
    Finset.sum_neg_distrib]

private lemma pair_cs (z) (v w) :
    ⟪M.rig X z (M.constPart X v),M.spin b o w⟫ =
      ⟪z,o.diff (drift (M.turn c) b v w)⟫ := by
  change ⟪M.rig X z (M.Z.tens 1 v.val), _⟫ = _
  simp only [spin_apply,inner_sum,M.tens_pair,star_one, one_mul,drift,map_sum,map_smul]

private lemma pair_sc (z) (v w) :
    ⟪M.rig X z (M.spin b o v),M.constPart X w⟫ =
      -⟪z,o.diff (drift (M.turn c) b w v)⟫ := by
  change ⟪_,M.Z.tens 1 w.val⟫ = _
  simp only [spin_apply,map_sum,sum_inner,M.tens_pair,o.skew,mul_one,
    smul_neg,inner_neg_right,drift,map_smul,inner_sum, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => by rw [real_inner_comm w ((M.turn c) (b i) v)])

private lemma pair_cc (z : X.Mat) (v w) :
    ⟪M.rig X z (M.constPart X v),M.constPart X w⟫ =
      ⟪v,w⟫ * ⟪z,1⟫ := by
  simpa only [star_one,one_mul,real_inner_smul_right] using! M.tens_pair 1 1 z v w

private lemma pair (z : X.Mat) (v w) :
    ⟪M.rig X z (M.rot b o (1+d X) v),M.rot b o (-d X) w⟫ =
      -⟪z,joint (M.turn c) b o.diff (d X) v w⟫ := by
  simp only [rot,sub_apply,smul_apply,map_sub,map_smul,
    inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    pair_ss,pair_sc,pair_cs,pair_cc,joint,inner_add_right]
  ring

lemma eq29 (hc : c.Detected S) (hv : S X) (v w) :
    joint (M.turn c) b o.diff (d X) v w = 0 := by
  refine ext_inner_left ℝ fun z => ?_
  rw [inner_zero_right, ← neg_eq_zero, ← M.pair]
  refine M.extend_pair ((M.rig X z).comp (M.rot b o (1+d X))) (M.rot b o (-d X))
    (fun i j => ?_) v w
  rw [ContinuousLinearMap.comp_apply, M.seed_eq b o hc hv, M.seed_eq b o hc hv]
  exact M.orthogonal hv i j z

lemma skew (hd : ∀ X, 0 ≤ d X) (hc : c.Detected S) : Skew (M.turn c) := by
  let b := stdOrthonormalBasis ℝ (LieAlg c.H)
  refine skew_of_drift _ b (fun v w => hc.total _ fun X hv o => ?_)
  have e := (joint_swap (M.turn c) b o.diff (d X) o.skew v w).symm
  rw [M.eq29 b o hc hv,M.eq29 b o hc hv,star_zero,sub_zero] at e
  exact (smul_eq_zero.mp e).resolve_left (by linarith [hd X])

lemma angular (hd : ∀ X, 0 ≤ d X) (hc : c.Detected S) : Angular (M.turn c) where
  skew := M.skew hd hc
  bracket b x := by
    refine bracket_of_curl b (M.skew hd hc)
      (fun v w => hc.total _ fun X hv o => ?_) x
    rw [← joint_sub (M.turn c) b o.diff (d X) (M.skew hd hc),
      M.eq29 b o hc hv,M.eq29 b o hc hv,sub_zero]

lemma gear (hd : ∀ X, 0 ≤ d X) (h : Tree S d) : Nonempty (Gear S d) := by
  obtain ⟨M⟩ := h.motor
  exact ⟨{
    V := M.V
    j := M.turn
    angular := fun _ => M.angular hd
    square := fun _ hc X hv o _ _ b v =>
      (joint_diag _ b o.diff (d X) (M.skew hd hc) v).mp (M.eq29 b o hc hv v v)
    natural := M.natural }⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Motor
