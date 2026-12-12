module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Laws
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Bundle

/-!
# Shear tests under rectangular splits
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit

namespace StateSpace

variable {A : StateSpace}
variable {X Y B C D E : Type}
variable [AddCommGroup Y] [AddCommGroup D] [AddCommGroup E]

private lemma zipShear (e : X ≃ B × C) (d : Y ≃+ D × E)
    (f : X → Y) (g : B → D) (h : C → E)
    (H : ∀ x, d (f x) = (g (e x).1, h (e x).2)) (p : X × Y) :
    zipChart e d.toEquiv (shear f p) =
      (shear g (zipChart e d.toEquiv p).1, shear h (zipChart e d.toEquiv p).2) := by
  change (((e p.1).1,(d (p.2 - f p.1)).1), (e p.1).2,(d (p.2 - f p.1)).2) = _
  rw [map_sub, H]
  rfl

lemma displacement_unzip [Facts] (e : X ≃ B × C) (d : Y ≃+ D × E)
    (f : X → Y) (g : B → D) (h : C → E)
    (H : ∀ x, d (f x) = (g (e x).1, h (e x).2))
    (x : A X) (y : A Y) :
    displacement g (gradeQuotient e x) (gradeQuotient d.toEquiv y) ^ 2 +
    displacement h (gradeKernel e x) (gradeKernel d.toEquiv y) ^ 2 ≤
    displacement f x y ^ 2 := by
  let z := zipChart e d.toEquiv
  have hZ (q k) : z (shear f (z.symm (q,k))) = (shear g q,shear h k) := by
    unfold z
    rw [zipShear e d f g h H, Equiv.apply_symm_apply]
  have l := dist_grade z (run (shear f) (x ⊠ y)) (x ⊠ y)
  rw [gradeQuotient_run z z _ _ _ hZ, gradeKernel_run z z _ _ _ hZ, gradeQuotient_zip, gradeKernel_zip] at l
  exact l

lemma displacement_pair (e : X ≃ B × C) (d : Y ≃+ D × E)
    (f : X → Y) (g : B → D) (h : C → E)
    (H : ∀ x, d (f x) = (g (e x).1, h (e x).2))
    (b : A B) (c : A C) (p : A D) (q : A E) :
    displacement f (run e.symm (b ⊠ c)) (run d.toEquiv.symm (p ⊠ q)) ^ 2 =
      displacement g b p ^ 2 + displacement h c q ^ 2 := by
  let z := zipChart e d.toEquiv
  have hZ : (shear f ⨟ z : (X × Y) ⇝ (B × D) ◇ (C × E)) = z ⨟ shear g ⨷ shear h :=
    Equiv.ext (zipShear _ _ _ _ _ H)
  have hr : run z (run e.symm (b ⊠ c) ⊠ run d.toEquiv.symm (p ⊠ q)) =
      (b ⊠ p) ⊠ (c ⊠ q) := by
    apply BundleLabels.label_injective
    simp [z]
    ac_rfl
  rw [displacement, ← dist_run z, ← run_seq, hZ, run_seq, hr, run_par, sq_pack]
  rfl

lemma displacement_pack
    (g : B → D) (h : C → E)
    (b : A B) (c : A C) (p : A D) (q : A E) :
    displacement (Prod.map g h) (b ⊠ c) (p ⊠ q) ^ 2 =
      displacement g b p ^ 2 + displacement h c q ^ 2 := by
  rw [← displacement_pair (Equiv.refl _) (AddEquiv.refl _) (Prod.map g h) _ _ (fun _ => rfl)]
  congr 2
  · exact (run_id _).symm
  · exact (run_id _).symm

end StateSpace

end OAI.NumberTheory.Transcendence.Schanuel
