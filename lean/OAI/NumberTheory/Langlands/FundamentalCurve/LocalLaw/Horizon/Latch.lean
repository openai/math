module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Bend

/-!
# Endpoint angular operators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology Module LieAlg
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {J : Wheel G V} {B : Belt (Stage G)} {x : Stage G}

/-- Common rise pattern of coupled fields at the origin. -/
def rise (a : ℝ) (z : LieAlg G) : Stage G :=
  fun i => ((refR i)⁻¹ * a, (refR i)⁻¹ • z)

variable {i j : Vertex} {d : Stage G → ℝ} {H : LieAlg G →ₗ[ℝ] LieAlg G}

lemma Bends.rise_two (p : Bends B d i j H) (a z v) :
    crank B (crank B d) 0 (rise a z) v =
      a * (v j).1 - a * (v i).1 -
      ⟪(gap i j • H) z, (v j).2 - (v i).2⟫ := by
  rw [p.two]
  simp only [rise,mul_inv_cancel_left₀ (refR_pos _).ne']
  rw [← sub_smul,show _ - (refR i)⁻¹ = -gap i j from (neg_sub _ _).symm,map_smul,
    neg_smul,inner_neg_left, LinearMap.smul_apply, sub_eq_add_neg _ (inner ..)]

variable (K : Wheel G V)

/-- Endpoint first-order action. -/
def latchMap (i : Vertex) :
    (Stage G →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V) :=
  ∑ k, (ContinuousLinearMap.apply ℝ ℝ (axis G (i,k))).smulRight (motor K k)

lemma latchMap_eq (i : Vertex) (L) :
    latchMap K i L = ∑ k, L (axis G (i,k)) • motor K k := by
  rw [latchMap,sum_apply]; rfl

lemma latchMap_coord (i : Vertex) {L : Stage G →L[ℝ] ℝ} (r z)
    (h : L (radialAxis G i) = r) (k : ∀ x, L (angleAxis i x) = ⟪z,x⟫) :
    latchMap K i L = r • 1 + K z := by
  rw [latchMap_eq,Fintype.sum_option,axis_none,motor_none,h]
  congr 1
  conv_rhs => rw [← (axes G).sum_repr' z,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => by rw [axis_some,motor_some,k,map_smul,real_inner_comm])

/-- Lower (negated) and upper endpoint latches. -/
def lo (B : Belt (Stage G)) (d : Stage G → ℝ) (i : Vertex) (x) :=
  (-latchMap K i) (crank B d x)

def hi (B : Belt (Stage G)) (d : Stage G → ℝ) (j : Vertex) (x) :=
  latchMap K j (crank B d x)

lemma Strut.gleam (S : Strut B J i j d) (s : Framed B) (n : i ≠ j)
    (sx : Silk d x) (v : Vertex → V) :
    gleam B x (axis G) (cord K v) d =
      hi K B d j x (v j) - lo K B d i x (v i) := by
  rw [hi,lo, neg_apply, neg_apply,sub_neg_eq_add, latchMap_eq,latchMap_eq,
    sum_apply,sum_apply, Horizon.gleam, Fintype.sum_prod_type,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [Finset.sum_eq_single i (s:=Finset.univ.erase j)]
  · rfl
  · intro k m l
    simp [S.other s (Ne.symm l) (Ne.symm (Finset.mem_erase.mp m).1) sx]
  · simp [n]

/-- Initial data of a latch, common to either endpoint. -/
structure Latched (B : Belt (Stage G)) (Q : LieAlg G →ₗ[ℝ] LieAlg G) (i : Vertex)
    (M : Stage G → (V →L[ℝ] V)) : Prop where
  silk : Silk M 0
  unit : M 0 = refR i • 1
  start (a z) : crank B M 0 (rise a z) = a • 1 - K (Q z)

/-- Smooth invertible near the origin (before determining Q if necessary). -/
def Lit (i : Vertex) (M : Stage G → (V →L[ℝ] V)) : Prop :=
  Silk M 0 ∧ M 0 = refR i • 1

lemma Latched.lit {K : Wheel G V} {Q M}
    (h : Latched K B Q i M) : Lit i M := ⟨h.silk,h.unit⟩

lemma Strut.latch_hi (S : Strut B J i j d) (s : Framed B)
    (p : Bends B d i j H) (n : i ≠ j) :
    Latched K B (gap i j • H) j (hi K B d j) := by
  refine ⟨(S.silk.crank s.silk).lin _, ?_, ?_⟩
  · rw [hi,latchMap_coord _ _ (refR j) 0, map_zero,add_zero]
    · simp [S.one s,n]
    · simp [S.one s,n]
  · intro a z
    unfold hi
    rw [crank_lin B (S.silk.crank s.silk),
      latchMap_coord _ _ a (-((gap i j • H) z)),map_neg,← sub_eq_add_neg]
    · simp [p.rise_two,n]
    · simp [p.rise_two,n]

lemma Strut.latch_lo (S : Strut B J i j d) (s : Framed B)
    (p : Bends B d i j H) (n : i ≠ j) :
    Latched K B (gap i j • H) i (lo K B d i) := by
  refine ⟨(S.silk.crank s.silk).lin _, ?_, ?_⟩
  · rw [lo,neg_apply,latchMap_coord _ _ (-(refR i)) 0, map_zero,add_zero,neg_smul,neg_neg]
    · simp [S.one s,Ne.symm n]
    · simp [S.one s,Ne.symm n]
  · intro a z
    unfold lo
    rw [crank_lin B (S.silk.crank s.silk),neg_apply,
      latchMap_coord _ _ (-a) ((gap i j • H) z),neg_smul]
    · abel
    · simp [p.rise_two,Ne.symm n]
    · simp [p.rise_two,Ne.symm n]

variable [CompleteSpace V] {M : Stage G → (V →L[ℝ] V)}

lemma Lit.un_latch (h : Lit i M) {w : Stage G → V} (p : Silk w 0) :
    ∃ v, Silk v 0 ∧ ∀ᶠ x in 𝓝 0, M x (v x) = w x := by
  have k : IsUnit (M 0) := by
    rw [h.2,← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr (refR_pos i).ne').map _
  have n : ∀ᶠ x in 𝓝 0, IsUnit (M x) :=
    h.1.cont.eventually (Units.isOpen.mem_nhds k)
  have s : Silk (fun x => Ring.inverse (M x)) 0 := by
    filter_upwards [n,h.1] with x u e
    exact (contDiffAt_ringInverse ℝ u.unit).comp x e
  refine ⟨_,s.act p,?_⟩
  filter_upwards [n] with x u using DFunLike.congr_fun (Ring.mul_inverse_cancel _ u) (w x)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
