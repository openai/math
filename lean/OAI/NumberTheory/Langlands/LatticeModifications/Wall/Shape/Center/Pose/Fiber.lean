module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glimpse
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.NPoly
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.NormalLaws

/-!
# The fiber polynomials in the Paint and Print bills
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pose

open MvPolynomial

variable {R : Roster} {S : Shape R} (c : S.Center) (p : c.TintPoly) (e : c.Garnish)

lemma capeX : (c.cape p e).normal X 0 =
    c.a.normal (c.lining X) 0 * c.tensor p e := by
  rw [cape, Regalia.weave_normal, ermine_normal]
  simp

private lemma lining_hom {ι : Type} (f : S.Panel → ι) (i) :
    (c.lining (X (R := ℚ) ∘ f) i).IsHomogeneous 1 := by
  unfold lining
  split
  · exact (isHomogeneous_X ..).neg
  · exact isHomogeneous_X ..

lemma tensor_hom {i} (hp : p.IsHomogeneous i) :
    (c.tensor p e).IsHomogeneous (i + ∑ t, e t) := by
  apply IsHomogeneous.mul
  · simpa only [one_mul] using hp.aeval (c.lining X) (lining_hom c id)
  · exact .prod _ _ _ (fun t _ => by
      simpa only [one_mul] using (isHomogeneous_X ..).pow (e t))

lemma exhibit_hom (j : ℕ)
    (h : p = 0 ∨ ∃ i, p.IsHomogeneous i ∧ j = c.a.dim + i + ∑ t, e t) :
    ((c.cape p e).normal (X (R := ℚ)) 0).IsHomogeneous j ∧
    (c.fringeDefect p e).IsHomogeneous (j - 1) ∧
    (j = 0 → c.fringeDefect p e = 0) := by
  rw [capeX, fringeDefect]
  rcases h with rfl | ⟨i,hp,rfl⟩
  · rw [tensor,map_zero,zero_mul,mul_zero,map_zero,mul_zero]
    exact ⟨isHomogeneous_zero .., isHomogeneous_zero .., fun _ => rfl⟩
  rw [add_assoc]
  have hx := tensor_hom c p e hp
  refine ⟨(c.a.homogeneous_normal _ (lining_hom c id) _ (isHomogeneous_zero ..)).mul hx,?_⟩
  rcases Nat.eq_zero_or_pos c.a.dim with hz | pos
  · rw [Mosaic.defect, hz, Finset.range_zero, Finset.sum_empty, zero_mul]
    exact ⟨isHomogeneous_zero .., fun _ => rfl⟩
  rw [show c.a.dim + (i + ∑ t, e t) - 1 = c.a.dim - 1 + (i + ∑ t, e t) by omega]
  refine ⟨(c.a.homogeneous_defect _ (lining_hom c some) _ (isHomogeneous_X ..).neg).mul ?_,
    fun e => False.elim (by omega)⟩
  have := hx.aeval (X (R := ℚ) ∘ some) fun _ => isHomogeneous_X ..
  rw [one_mul] at this
  have r : rename (R := ℚ) (some (α := S.Panel)) = aeval (X ∘ some) := by
    ext i : 1; simp
  rw [r]
  exact this

variable {A : Type*} [CommRing A] [Algebra ℚ A]

lemma cape_eval (x : S.Panel → A) :
    aeval x ((c.cape p e).normal (X (R := ℚ)) 0) =
      c.a.normal (c.lining x) 0 * aeval x (c.tensor p e) := by
  rw [capeX, map_mul, ← AlgHom.coe_toRingHom, Mosaic.map_normal, map_zero]
  congr 2
  funext i
  simp only [Function.comp_apply, lining]
  split <;> simp

lemma fringe_eval (x : Option S.Panel → A) :
    aeval x (c.fringeDefect p e) =
      c.a.defect (c.lining (x ∘ some)) (-x none) * aeval (x ∘ some) (c.tensor p e) := by
  rw [fringeDefect, map_mul, aeval_rename, ← AlgHom.coe_toRingHom,
    Mosaic.map_defect, map_neg, AlgHom.coe_toRingHom, aeval_X]
  congr 2
  funext i
  simp only [Function.comp_apply, lining]
  split <;> simp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pose
