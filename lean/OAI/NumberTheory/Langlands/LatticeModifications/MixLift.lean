module

public import OAI.NumberTheory.Langlands.LatticeModifications.MerMix
public import OAI.NumberTheory.Langlands.WittVector.Unit

/-!
# High lifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt Wall
variable {G : Ground} {F : FieldOver G} {n : ℕ} {E : Type}
local notation "ι" => algebraMap F.W F.Frame
variable {d : ℝ} {m : ℕ}

namespace Gauge

local notation "M" => MatFamily n E F.W

private lemma small (u : M) (m : ℕ) :
    ∃ a : Gauge n E F.W,
      matrix a = 1 + ((G.p : F.W) ^ (m+1)) • u ∧ Congr (F.level m) a 1 := by
  let v := 1 + ((G.p : F.W) ^ (m+1)) • u
  let f : F.W →+* unitBall F.K := WittVector.constantCoeff
  have hv (e) : IsUnit (v e) := by
    rw [Matrix.isUnit_iff_isUnit_det,WittVector.isUnit_iff_coeff_zero]
    change IsUnit (f _)
    have eq : f.mapMatrix (v e) = 1 := by
      refine Matrix.ext fun i j => ?_
      change f (v e i j) = _
      simp [v,Matrix.one_apply]
    rw [RingHom.map_det,eq,Matrix.det_one]
    exact isUnit_one
  refine ⟨fun e => (hv e).unit,rfl,congr_iff.mpr fun e i j => ?_⟩
  rw [map_one]
  change _ + (G.p:F.W)^(m+1) * u e i j - _ ∈ _
  rw [add_sub_cancel_left, pow_succ, mul_assoc]
  exact Ideal.mem_span_singleton.mpr ⟨_,rfl⟩

variable {x : Gauge n E F.Frame}

private lemma small_div (r : F.W) (s : F.Frame) (hrs : ι r * s = 1)
    (h : MatFamily.Mix F d (s • (matrix x - 1)) ((m+1 : ℕ) : ℤ)) :
    ∃ a u, matrix a = 1 + ((G.p : F.W) ^ (m+1)) • (r • u : M) ∧
      Congr (F.level m) a 1 ∧ Congr (F.depth d) x (map ι a) := by
  have he (e i j) : ∃ y : F.W,
      (matrix x - 1) e i j - ι ((G.p:F.W)^(m+1)*(r*y)) ∈ F.depth d := by
    obtain ⟨w,hw,hh⟩ := F.mem_mix_nat.mp (h e i j)
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hw
    change s * _ - _ ∈ _ at hh
    have := (F.depth d).mul_mem_left (ι r) hh
    rw [mul_sub,← mul_assoc,hrs,one_mul,← map_mul,mul_left_comm r] at this
    exact ⟨_,this⟩
  choose y hy using he
  let u : M := fun e => Matrix.of (y e)
  obtain ⟨a,ha,hc⟩ := small (F:=F) (r • u) m
  refine ⟨a,_,ha,hc,congr_iff.mpr fun e i j => ?_⟩
  rw [matrix_map, ha,map_add,map_one,Pi.add_apply,Matrix.add_apply,← sub_sub]
  exact hy e i j

lemma high_lift (h : MatFamily.Mix F d (matrix x - 1) ((m+1 : ℕ) : ℤ)) :
    ∃ a, Congr (F.level m) a 1 ∧ Congr (F.depth d) x (map ι a) := by
  rw [← one_smul F.Frame (matrix x - 1)] at h
  obtain ⟨_,_,_,ha⟩ := small_div 1 1 (by simp) h
  exact ⟨_,ha⟩

open Step.Edge

lemma edge_lift (s : Step n E) (t : Tag G.p F.K)
    (h : MatFamily.Mix F d ((t.z⁻¹).val • (matrix x - 1)) ((m+1 : ℕ) : ℤ)) :
    ∃ a : s.Edge t.α,
      (Congr (F.level m) (src a) 1 ∧ Congr (F.level m) (dst a) 1) ∧
      Congr (F.depth d) x (map ι (src a)) := by
  obtain ⟨a,u,ha,hc,hx⟩ := small_div t.α _ t.z.val_inv h
  obtain ⟨b,hb,hd⟩ := small (F:=F) (s.rev.shrink t.α * u * s.shrink t.α) m
  refine ⟨mk a b ?_,⟨hc,hd⟩,hx⟩
  rw [ha,hb]
  constructor
  · unfold SemiconjBy
    rw [mul_add,add_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,← mul_assoc,← mul_assoc,
      Step.shrink_mul_shrink_rev,smul_mul_assoc,one_mul]
  · unfold SemiconjBy
    rw [mul_add,add_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,mul_assoc,
      Step.shrink_mul_shrink_rev,mul_smul_comm,mul_smul_comm,mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge
