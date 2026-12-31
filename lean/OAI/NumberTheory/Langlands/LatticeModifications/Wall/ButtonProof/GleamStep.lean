module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof.Gleam

/-! # A step transports the tangent plus a divided ripple -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
open Tags _root_.OAI.NumberTheory.Langlands.Witt

variable {G : Ground} {F : FieldOver G}
local notation "D" => F.osc.Frame
local notation "A" => F.osc.W
local notation "O" => F.osc.ball
local notation "ι" => algebraMap A D
local notation "ρ" => Frame.red G.p F.K
variable {I : Type}
local notation "Ω" => (I → O)
variable {n : ℕ} {E : Type}
local notation "Ga" => Gauge n E
open Gauge

lemma gleam_upper {b : Prism F} {s} (S : Step n E) (u : Ω → S.UpperIdx → D)
    (h : ∀ i, (fun z => u z i) ∈ shimmer F I) :
    Gleam b s (fun z => S.upper (b.depth • u z))
      (fun z => S.off (fun i => ρ (u z i))) := by
  refine ⟨fun z => S.off (u z),fun e i j => ?_,fun z => S.map_off ..,fun z => ?_⟩
  · simp only [Step.off,Matrix.of_apply]
    split
    · exact h _
    · exact shimmer_const _ _
  rw [Step.matrix_upper]
  congr 2
  ext e i j
  simp only [Step.off,Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply]
  split
  · rfl
  · simp

lemma tag_res (T : Tag G.p F.K) : ρ (ι T.α) = G.p := by
  obtain ⟨a,ha,h⟩ := T.deep
  rw [← comap_depth,Ideal.mem_comap] at h
  have k := red_zero ha _ h
  rwa [map_sub,map_natCast,map_sub,map_natCast,sub_eq_zero] at k

lemma gleam_step {b : Prism F} {s} (S : Step n E)
    (c : Ga D) (t : Dˣ) (ht : ρ t = G.p)
    (u u' : Ω → S.UpperIdx → D)
    (hu : ∀ i, (fun z => u z i) ∈ shimmer F I)
    (hu' : ∀ i, (fun z => u' z i) ∈ shimmer F I)
    (x y x' y' : Ω → Ga D)
    (hx : ∀ z, x' z = x z * (c * S.upper (b.depth • u z)) * S.diag t)
    (hy : ∀ z, y' z = y z * (c * S.upper (b.depth • u' z)) * S.diag t)
    {v} (h : Gleam b s (fun z => (x z)⁻¹ * y z) v) :
    Gleam b s (fun z => (x' z)⁻¹ * y' z)
      (fun z => turn (c * S.diag t) v z +
        S.off (fun i => Laurent.pz G.p _ (-1) * (ρ (u' z i) - ρ (u z i)))) := by
  let d : D := ↑(t⁻¹)
  have hd : ρ d = Laurent.pz G.p _ (-1) := by
    apply (t.isUnit.map ρ).mul_left_cancel
    rw [← map_mul, Units.mul_inv, map_one,ht,← Laurent.pz_one,
      ← Laurent.pz_add]
    simp
  have U := gleam_upper (b := b) (s := s) S (fun z => -(d • u z)) (fun i =>
    (shimmer ..).neg_mem ((shimmer ..).mul_mem (shimmer_const _ _) (hu i)))
  have V := gleam_upper (b := b) (s := s) S (fun z => d • u' z) (fun i =>
    (shimmer ..).mul_mem (shimmer_const _ _) (hu' i))

  convert (U.mul (h.conj (c * S.diag t))).mul V using 1
  · have pass (l : S.UpperIdx → D) :
        S.upper (b.depth • l) * S.diag t = S.diag t * S.upper (b.depth • d • l) := by
      rw [← Step.across_iff_diag]
      have a := S.across_upper (b.depth • d • l) t.val
      rwa [smul_comm t.val, smul_smul t.val, Units.mul_inv, one_smul] at a
    funext z
    rw [hx,hy,smul_neg,Step.upper_neg]
    simp [mul_assoc,pass]
  funext z
  rw [Pi.add_apply,Pi.add_apply, add_comm (S.off _) (turn _ _ z), add_assoc, ← Step.off_add]
  congr 2
  funext i
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,map_neg,map_mul,hd,mul_sub]
  abel

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
