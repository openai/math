module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Sphere
public import OAI.NumberTheory.RankCircuits.LT.Match.Adams

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

def iw : Subgroup (GL2 v.F) where
  carrier := {x | x ∈ v.ballG ∧ ‖x.c‖ < 1}
  one_mem' := ⟨v.ballG.one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨hx,cx⟩ ⟨hy,cy⟩
    refine ⟨v.ballG.mul_mem hx hy, ?_⟩
    rw [mul_c]
    apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
    rw [norm_mul, norm_mul]
    exact max_lt
      (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (mem_ballG.mp hy).1) cx)
      (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (mem_ballG.mp hx).2.2.2.1) cy)
  inv_mem' := by
    rintro x ⟨hx,cx⟩
    refine ⟨v.ballG.inv_mem hx, ?_⟩
    simpa [inv_c, (mem_ballG.mp hx).2.2.2.2]

lemma mem_iw {x} : x ∈ v.iw ↔ x ∈ v.ballG ∧ ‖x.c‖ < 1 := Iff.rfl

lemma iw_le : v.iw ≤ v.ballG := fun _ h => h.1

lemma iw_open : IsOpen (v.iw : Set (GL2 v.F)) :=
  v.ballG_open.inter (isOpen_lt
    (show Continuous (fun x : GL2 v.F => ‖x.c‖) by fun_prop) (continuous_const (y := 1)))

lemma iw_compact : IsCompact (v.iw : Set (GL2 v.F)) :=
  v.ballG_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ v.iw_open) v.iw_le

def eI : Amp (GL2 (Ade K)) := (Amp.sub v.iw).push v.place.postG

def U : Amp (GL2 (Ade K)) :=
  v.rootQ • (v.eI * point (diagA v.P) * v.eI)

def CI (k n : ℕ) : Amp (GL2 (Ade K)) :=
  (v.U^(k*(n+2)) - ((v.size : ℂ)⁻¹ ^ k) • (v.Z^k * v.U^(k*n))) * v.eI

def CS (k n : ℕ) : Amp (GL2 (Ade K)) :=
  (adams (k*(n+2)) v.T v.Z - ((v.size : ℂ)⁻¹ ^ k) • (v.Z^k * adams (k*n) v.T v.Z)) * v.eK

lemma eI_avg : v.eI.Avg (v.iw.map v.place.postG) :=
  (avg_sub v.iw_compact).push v.place.continuous_postG

@[simp] lemma eI_mul_self : v.eI * v.eI = v.eI := v.eI_avg.idem

@[simp] lemma star_eI : star v.eI = v.eI := v.eI_avg.star_eq

lemma point_mul_eI {x} (hx : x ∈ v.iw) :
    point (v.place.postG x) * v.eI = v.eI :=
  v.eI_avg.left _ ⟨x,hx,rfl⟩

lemma eI_mul_point {x} (hx : x ∈ v.iw) :
    v.eI * point (v.place.postG x) = v.eI :=
  v.eI_avg.right _ ⟨x,hx,rfl⟩

lemma eI_act_fixed {f : GL2 (Ade K) → ℂ} (hf : Continuous f) :
    v.eI.act f = f ↔ ∀ g, ∀ k ∈ v.iw, f (g * v.place.postG k) = f g := by
  rw [v.eI_avg.fixed_iff hf]
  simp

@[simp] lemma eI_mul_U : v.eI * v.U = v.U := by
  rw [U, mul_smul_comm, ← mul_assoc, ← mul_assoc, eI_mul_self]

@[simp] lemma U_mul_eI : v.U * v.eI = v.U := by
  rw [U, smul_mul_assoc, mul_assoc, eI_mul_self]

@[simp] lemma eK_mul_eI : v.eK * v.eI = v.eK := by
  apply v.eI_avg.mul_of_right
  rintro _ ⟨x,h,rfl⟩
  exact v.eK_mul_point (v.iw_le h)

@[simp] lemma eI_mul_eK : v.eI * v.eK = v.eK := by
  apply v.eI_avg.mul_of_left
  rintro _ ⟨x,h,rfl⟩
  exact v.point_mul_eK (v.iw_le h)

@[simp] lemma CI_mul_eI (k n : ℕ) : v.CI k n * v.eI = v.CI k n := by
  rw [CI, mul_assoc, eI_mul_self]

@[simp] lemma CS_mul_eK (k n : ℕ) : v.CS k n * v.eK = v.CS k n := by
  rw [CS, mul_assoc, eK_mul_self]

@[simp] lemma eI_mul_CI (k n : ℕ) : v.eI * v.CI k n = v.CI k n := by
  have h : Commute v.eI v.U := v.eI_mul_U.trans v.U_mul_eI.symm
  have hc : Commute v.eI (v.CI k n) :=
    ((h.pow_right _).sub_right ((((v.Z_commute _).symm.pow_right _).mul_right (h.pow_right _)).smul_right
      _)).mul_right (.refl _)
  rw [hc.eq, CI_mul_eI]

@[simp] lemma eK_mul_CS (k n : ℕ) : v.eK * v.CS k n = v.CS k n := by
  have z := (v.Z_commute v.eK).symm
  have h i := Commute.adams_right i (show Commute v.eK v.T from v.eK_mul_T.trans v.T_mul_eK.symm) z
  have hc : Commute v.eK (v.CS k n) :=
    ((h _).sub_right (((z.pow_right _).mul_right (h _)).smul_right _)).mul_right (.refl _)
  rw [hc.eq, CS_mul_eK]

end Spot

end OAI.NumberTheory.RankCircuits.LT
