module

public import OAI.NumberTheory.Langlands.Price.MassDef
public import OAI.NumberTheory.Langlands.TriCat.TriBiprod
public import OAI.NumberTheory.Langlands.IsCharge
import OAI.NumberTheory.Langlands.Price.Mismatch
import OAI.NumberTheory.Langlands.MassSplit

/-!
# Finite filtrations
-/

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits

public section

namespace TriCat

/-- `Layered X Y`: X has a finite filtration with graded sum Y. -/
inductive Layered (C : TriCat) : C → C → Prop
  | iso {x y} (e : x ≅ y) : Layered C x y
  | add {a b x y g} (l : Layered C a g) (t : C.ext a x b)
      (e : y ≅ g ⊞ b) : Layered C x y

variable {C : TriCat.{0}} {x y u v : C}

lemma Layered.congr (ix : x ≅ u) (iy : y ≅ v) (h : C.Layered x y) :
    C.Layered u v := by
  cases h with
  | iso e => exact .iso (ix.symm ≪≫ e ≪≫ iy)
  | add l t e => exact .add l (t.of_iso (.refl _) ix (.refl _)) (iy.symm ≪≫ e)

lemma Layered.read {G : Type*} [AddCommGroup G] {W : C → G} (hw : IsCharge W)
    (h : C.Layered x y) : W x = W y := by
  induction h with
  | iso e => exact hw.iso e
  | add l t e ih => rw [hw t, ih, hw.iso e, hw (C.biprod_tri _ _).ext]

end TriCat
end

namespace Price
variable {C : TriCat.{0}} (P : Price C) {a b δ : ℝ} {x y : C}


private lemma mass_piece' (h : a ≤ b) (x : C) :
    P.mass (P.piece a b x) = P.mass (P.upper a x) - P.mass (P.upper b x) := by
  rw [P.mass_piece h]
  linarith [P.mass_cut a x, P.mass_cut b x]

private lemma mass_add (h : a ≤ b) {z : C} (e : z ≅ x ⊞ y) :
    P.mass (P.piece a b z) = P.mass (P.piece a b x) + P.mass (P.piece a b y) := by
  simp only [P.mass_piece' h]
  rw [P.mass_iso ((P.upper_iso a e).some ≪≫ (P.upper_biprod ..).some), P.mass_biprod,
      P.mass_iso ((P.upper_iso b e).some ≪≫ (P.upper_biprod ..).some), P.mass_biprod]
  abel

private lemma upper_add {G : Type*} [AddCommGroup G] {W : C → G} (hw : IsCharge W)
    (p) {z : C} (e : z ≅ x ⊞ y) :
    W (P.upper p z) = W (P.upper p x) + W (P.upper p y) := by
  rw [hw.iso ((P.upper_iso p e).some ≪≫ (P.upper_biprod ..).some),
    hw (C.biprod_tri _ _).ext]


private lemma route {V : Type*} [AddCommGroup V] {R : C → V} (hr : IsCharge R)
    {g b : C} (e : y ≅ g ⊞ b) (a x : C) (p : ℝ) :
    R (P.upper p y) - R (P.upper p x) =
      (R (P.upper p g) - R (P.upper p a)) + P.mismatch R p a x b := by
  rw [P.upper_add hr p e, mismatch]
  abel

public theorem layer_bound {G : Type*} [NormedAddCommGroup G] {W : C → G}
    (hw : IsCharge W) {K : ℝ} (hk : 0 ≤ K) (hb : ∀ Y, ‖W Y‖ ≤ K * P.mass Y)
    (h : C.Layered x y) (p : ℝ) (d : 0 < δ) (l : δ ≤ 1/2) :
    ‖W (P.upper p y) - W (P.upper p x)‖ ≤ K * (
      3*P.mass (P.piece p (p+δ) y)
        + δ⁻¹ * turnIm p (P.Z (P.upper p y) - P.Z (P.upper p x))
        - turnRe p (P.Z (P.upper p y) - P.Z (P.upper p x))) := by
  induction h with
  | iso e =>
    obtain ⟨i⟩ := P.upper_iso p e
    rw [hw.iso i, P.Z_iso i]
    simpa using mul_nonneg hk (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (P.mass_nonneg (P.piece p (p+δ) _)))
  | @add a b x y g _ t e ih =>
    rw [route P hw e a, route P P.isCharge e a, turnIm_add, turnRe_add,
      P.mass_add (by linarith) e]
    refine (norm_add_le ..).trans ?_
    convert add_le_add ih (P.mismatch_bound hw hk hb t p d l) using 1
    ring

end Price
end OAI.NumberTheory.Langlands
