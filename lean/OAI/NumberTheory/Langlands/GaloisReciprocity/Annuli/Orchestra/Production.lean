module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra.Magnet

/-!
Motor production.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands OAI.ArithmeticGeometry.Langlands.FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra

open scoped TensorProduct Matrix.Norms.Elementwise
open Paint Reflect Costume Pricing Disc ArithmeticGeometry.Langlands.PlusSt ArithmeticGeometry.Langlands.PlusSt Tube Index Axle Matrix LinearAlgebra.Langlands.MatrixTape LinearAlgebra.Langlands.MatrixTape

variable {p : ℕ}[Fact p.Prime]
variable {L : Type}[NontriviallyNormedField L]
variable {ι : Type}[Fintype ι][DecidableEq ι]{d : ι → ℕ}

variable {R S : Type}[CommRing R][CommRing S]

private lemma push_scalar {I : Type}[Fintype I][DecidableEq I]
    (A B : Matrix I I R) (x : R) :
    A * ((x • (1 : Matrix I I R)) * B) = x • (A * B) := by
  rw [smul_mul_assoc, one_mul, mul_smul_comm]

private lemma handmap {F : Type}[FunLike F R S][ZeroHomClass F R S]
    (A : Blocks d R) (g : F) :
    (hand A).map g = hand (fun i => (A i).map g) :=
  hand_map _ _ (map_zero g) _ fun _ => rfl

private lemma handmul (A B : Blocks d R) :
    hand A * hand B = hand (fun i => A i * B i) :=
  hand_mul _ _ _ fun _ => rfl

private lemma peel [Algebra L R][Algebra L S]
    {F : Type}[FunLike F R S][LinearMapClass F L R S]
    (K : Matrix (Shape d) (Shape d) L) (A : Blocks d R) (g : F) :
    (K.map (algebraMap L R)* hand A).map g =
    K.map (algebraMap L S)* hand (fun i => (A i).map g) := by
  rw [← handmap]
  ext
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, ← Algebra.smul_def, map_smul]

variable [NormedAlgebra ℚ_[p] L][Theory]
variable {f : Frame p d L} {z : Gp p → L} {k a : ℕ} {w : ∀ i, Fin (d i) → Fin (k + 1)}
variable (t : Mask (Shape d) L)
variable (F : ∀ i, DirectFrame k (fun g => twisted f z g i))

private def blade :=
  t.full⁻¹.val.map (algebraMap _ _)* hand (fun i => (F i).B)

private lemma gal :
    ∀ᶠ g in 𝓝 1,
      (conj f z t g).map (algebraMap _ _)* (blade t F).map (galoisL p L g)
        = blade t F := by
  have h := eventually_all.mpr fun i => (F i).galois_B
  filter_upwards [h] with g hg
  unfold blade conj
  rw [peel, Matrix.map_mul, Matrix.map_mul]
  rw [mul_assoc, ← mul_assoc (t.full.val.map _), ← Matrix.map_mul (L := t.full.val), t.full.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_assoc, handmap]
  rw [hand_mul _ _ _ hg]

variable (P : ∀ i, Panel (F i) a (w i))

def rows (w : ∀ i, Fin (d i) → Fin (k + 1)) :=
  rowWeight (fun i j => (w i j).val)

private lemma split_panel :
    (blade t F).map (dye L (view p a)) * (handU (fun i => (P i).ref)).val =
    (cross (algebraMap _ _) t.full⁻¹ * handU (fun i => (P i).basis)).val *
      diagonal (fun l => glassBead p L a ^ rows w l) := by
  have e : diagonal (fun l => glassBead p L a ^ rows w l) =
    hand (fun i => diagonal (fun j => glassBead p L a ^ (w i j).val)) :=
    (hand_diag (fun i j => glassBead p L a ^ (w i j).val)).symm
  rw [e, Units.val_mul, cross_val, blade, peel, mul_assoc, mul_assoc]
  simp only [handU, handmul]
  simp_rw [Panel.split]

private def back :=
  hand (fun i => (F i).D) * t.full.val.map (algebraMap _ _)

private lemma front :
    blade t F * back t F = tL p L ^ k • 1 := by
  unfold blade back
  rw [mul_assoc, ← mul_assoc (hand _), handmul]
  simp_rw [DirectFrame.BD]
  rw [hand_scalar, push_scalar,
      ← Matrix.map_mul, t.full.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

private lemma rear :
    back t F * blade t F = tL p L ^ k • 1 := by
  unfold blade back
  rw [mul_assoc, ← mul_assoc (t.full.val.map _), ← Matrix.map_mul, t.full.mul_inv,
     Matrix.map_one _ (map_zero _) (map_one _), one_mul, handmul]
  simp_rw [DirectFrame.DB, hand_scalar]

include P in
theorem motor {sharp : Bool} (h : t.Valid (hidden f) (shown f) sharp (rows w))
    (v : Gp p → Tape (Shape d) L)
    (b : ∀ g, ‖conj f z t g‖ ≤ 1) (act : ∀ g x, v g x = conj f z t g *ᵥ x) :
    Nonempty (Motor k a sharp (tone t) v) := by
  obtain ⟨U, V, Z, hf, u, l, s, c, g⟩ := factor h (algebraMap _ _) (fun i => (P i).basis)
  refine ⟨⟨blade t F, back t F, front t F, rear t F,
    hand (fun i => (F i).F), ?_, hand (fun i => (F i).N), ?_, ?_, ?_,
    rows w, fun _ => Nat.lt_succ_iff.mp (w _ _).isLt, tune t sharp, phase_ok h,
    handU (fun i => (P i).ref), ?_, _, split_panel t F P,
    U, V, Z, hf, u, l, s, c, g⟩⟩
  · exact (handU (fun i => (F i).unit.unit)).isUnit
  · rw [blade, peel, handmap, mul_assoc, handmul]
    simp_rw [DirectFrame.phi_B]
  · rw [blade, peel, handmap, mul_assoc, handmul, ← Matrix.mul_neg, hand_neg]
    simp_rw [DirectFrame.diff_B]
  · filter_upwards [gal t F] with g hg using ⟨_, hg, b g, act g⟩
  · filter_upwards [eventually_all.mpr fun i => (P i).fixed] with j hj
    exact hand_map _ _ (map_zero _) _ hj

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra
