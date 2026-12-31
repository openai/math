module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Registers
public import OAI.NumberTheory.Langlands.Book.Book
public import OAI.NumberTheory.Langlands.SparseDefs
import OAI.NumberTheory.Langlands.Traffic

/-!
# Sparse reading estimates for echoes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Registers

open Combinatorics.Langlands

set_option autoImplicit false

open Real

/-- A short leak makes the readings equivalent; hence low traffic. -/
private theorem charge {O R : Type} [Finite O] [Nonempty O] {D : Set R} (d : O → R)
    (hd : ∀ w, d w ∈ D) (fd : D.Finite)
    (r s : Reading O)
    (hsame : ∀ w w', d w = d w' → (r.part.same w w' ↔ s.part.same w w')) :
    r.toll s ≤ 2 * logSize D := by
  classical
  have go (r s : Reading O)
      (he : ∀ w w', d w = d w' → r.part.same w w' → s.part.same w w') :
      r.traffic s ≤ logSize D := by
    rw [Reading.traffic_le_iff]
    intro a
    have ex : ∀ x ∈ r.meets s a, ∃ w, r.part.same a w ∧ s.part.label w = x := fun _ h => h
    choose! f hf eq using ex
    refine logSize_le_of_injOn (fun x => d (f x)) (fun _ _ => hd _) ?_ fd
    intro x hx y hy e
    rw [← eq x hx, ← eq y hy, Partn.label_eq]
    exact he _ _ e ((hf x hx).symm.trans (hf y hy))
  rw [two_mul]
  exact add_le_add (go _ _ (fun _ _ h => (hsame _ _ h).mp))
    (go _ _ (fun _ _ h => (hsame _ _ h).mpr))

variable {k : ℕ} {Y : Type} [NeZero k] [Finite Y]

private lemma Xr : X k Y = ((page k Y).read x).point := by
  rw [X, ← Page.point_indicator]
  congr 1
  ext i
  fin_cases i <;> simp +decide [u,x]

private lemma Zr : Z k Y = ((page k Y).read z).point := by
  rw [Z, ← Page.point_indicator]
  congr 1
  ext i
  fin_cases i <;> simp +decide [v,z]

private lemma Jr : J k Y = ((page k Y).read xz).point := by
  rw [J, ← Page.point_indicator]
  congr 1
  ext i
  fin_cases i <;> simp +decide [u,v,xz]

private lemma Cr : C k Y = ((page k Y).read zᶜ).negPoint := by
  rw [C, ← Page.point_indicator_sub_one]
  congr 1
  ext i
  fin_cases i <;> simp +decide [v,z]

lemma X_shear [AddCommGroup Y] (y : Y) :
    (X k Y).comap (shear k y) = X k Y := by
  rw [Xr, ← Reading.point_comap]
  refine congrArg Reading.point (Reading.ext (Partn.ext fun a b => ?_))
  simp only [Reading.part_comap, Partn.same_comap, Page.part_read, same_x,
      shear_apply]

lemma X_tilt (e : Equiv.Perm (ZMod k)) :
    (X k Y).comap (tilt Y e) = X k Y := by
  rw [Xr, ← Reading.point_comap]
  refine congrArg Reading.point (Reading.ext (Partn.ext fun a b => ?_))
  simp only [Reading.part_comap, Partn.same_comap, Page.part_read, same_x,
      tilt_apply]

lemma J_shear [AddCommGroup Y] (y : Y) :
    (J k Y).comap (shear k y) = J k Y := by
  rw [Jr, ← Reading.point_comap]
  refine congrArg Reading.point (Reading.ext (Partn.ext fun a b => ?_))
  simp only [Reading.part_comap, Partn.same_comap, Page.part_read, same_xz,
      shear_apply]

lemma J_tilt (e : Equiv.Perm (ZMod k)) :
    (J k Y).comap (tilt Y e) = J k Y := by
  rw [Jr, ← Reading.point_comap]
  refine congrArg Reading.point (Reading.ext (Partn.ext fun a b => ?_))
  simp only [Reading.part_comap, Partn.same_comap, Page.part_read, same_xz,
      tilt_apply]
  by_cases h : a.1 = b.1 <;> simp [h]

variable [Nonempty Y]
variable {M : Type*} [MetricSpace M] [Zero M] [CAT0Cone M]
    (B : Book (Ω k Y) M) {δ : ℝ}

-- Fuse Z on tilt with X.
omit [Nonempty Y] in
theorem fuse (e : Equiv.Perm (ZMod k)) :
    coneAdd (B ((Z k Y).comap (tilt Y e))) (B (X k Y)) = B (J k Y) := by
  rw [← J_tilt e, ← X_tilt e, X, Z, J, ← Page.point_comap, ← Page.point_comap,
    ← Page.point_comap, ← Book.map_point_add, add_comm v]

-- A small ambiguity in the amount preserves C = minus Z.
lemma mild_dist (sp : B.Sparse) (a : Amount k Y) (t : Y → ZMod k)
    (small : 1 + logSize (Set.range fun w => a w - t w.2) ≤ δ) :
    dist (B (C k Y)) (B ((C k Y).comap (shift a))) ^ 2 ≤ 400 * B.rate * δ := by
  rw [Cr, ← Reading.negPoint_comap, Book.dist_negPoint]
  apply (sp _ _).trans
  let D := Set.range fun w => a w - t w.2
  have toll := charge (O := Ω k Y) (fun b => a b.2 - t b.2.2)
    (D := D) (fun _ => ⟨_,rfl⟩) (Set.toFinite _)
  let r := (page k Y).read zᶜ
  have h : r.toll (r.comap (shift a)) ≤ 2 * logSize D := by
    refine toll _ _ (fun b c eq => ?_)
    simp only [Reading.part_comap, Partn.same_comap, Page.part_read, r,same_not_z,
      shift_apply]
    by_cases e : b.2.2 = c.2.2
    · rw [e, sub_left_inj] at eq
      simp [eq,e]
    · simp [e]
  calc
    _ ≤ 200 * B.rate * (2 * δ) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) B.rate_nonneg)
      linarith
    _ = _ := by ring

omit [CAT0Cone M] in
lemma audible_dist (sp : B.Sparse) (a : Amount k Y) (e : Equiv.Perm (ZMod k))
    (small : 1 + logSize (Set.range fun w => a w - e w.1) ≤ δ) :
    dist (B ((X k Y).comap (shift a))) (B ((Z k Y).comap (tilt Y e))) ^ 2 ≤
      400 * B.rate * δ := by
  rw [Xr, Zr, ← Reading.point_comap, ← Reading.point_comap]
  apply (sp _ _).trans
  let D := Set.range fun w => a w - e w.1
  let r := ((page k Y).read x).comap (shift a)
  let s := ((page k Y).read z).comap (tilt Y e)
  have h : r.toll s ≤ 2 * logSize D := by
    refine charge (D := D) (fun b => a b.2 - e b.2.1) (fun _ => ⟨_,rfl⟩) (Set.toFinite _)
      r s (fun b c eq => ?_)
    simp only [Reading.part_comap, Partn.same_comap, Page.part_read, r,s,same_x,same_z,
      shift_apply, tilt_apply]
    have eqn (b : Ω k Y) :
        b.1 + a b.2 = b.1 + e b.2.1 + (a b.2 - e b.2.1) := by abel
    rw [eqn b,eqn c,eq,add_left_inj]
  calc
    _ ≤ 200 * B.rate * (2 * δ) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) B.rate_nonneg)
      linarith
    _ = _ := by ring

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Registers
