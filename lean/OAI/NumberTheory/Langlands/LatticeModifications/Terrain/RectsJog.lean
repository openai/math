module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.JogKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Tender

/-!
# Moving full words along jogs
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace LatticeModifications.Terrain

open Supply Author

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
variable [GenericKit.{0}] [VelocityKit.{0}]
variable (o : Outpost B) {l : S.Scope o.p} {a b : ℕ → S.QuakeShape}
    {t : Terrain l a} {u : Terrain l b}
    (hD : o.choir.Echo) {f : Face} {w : Sigils}
include hD

-- Same proof as Coincide.rect.
lemma Coincide.rect_word {x : t.poses w.forget} {y : u.poses w.forget}
    (h : t.Coincide u f x y) (ha : w.forget.face ⊆ f) :
    o.vox.rect t w x = o.vox.rect u w y := by
  refine o.vox.weave.tuck_congr _ _ _ fun i hi => ?_
  have hi' : i.1 ∈ w.forget := Finset.mem_image_of_mem _ hi
  have hz : i.1.slot ∈ w.forget.slots := Finset.mem_image_of_mem _ hi'
  rw [o.vox.signalCut_eq _ _ _ _ _ _ hz, o.vox.signalCut_eq _ _ _ _ _ _ hz]
  exact Vox.chip_echo (D := o.vox) hD _ _ _ (h _ (ha (Finset.mem_image_of_mem _ hi')) hz _)

lemma rects_jog [JogKit] {J : S.Jog}
    (ht : t.Fits f) (hu : u.Fits f) (hr : ∀ j, J.Runs f t u j)
    (ha : w.forget.face ⊆ f) (n : ℕ) :
    rects o t w n ⊆ rects o u w (n+1) ∧
    rects o u w n ⊆ rects o t w (n+1) := by
  have c : Covers f t u (fun _ => J) w.forget.slots := by
    refine JogKit.covers ⟨ht,hu,?_,fun j _ => hr j⟩
    intro i hi
    obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image_of_mem _ (ha (Finset.mem_image_of_mem _ h))
  constructor
  · rintro _ ⟨x,⟨hx,h⟩,rfl⟩
    obtain ⟨y,e,k⟩ := c.forward x
    exact ⟨y, ⟨k _ hx, e.offset ▸ h⟩, ((c.echo e).rect_word o hD ha).symm⟩
  · rintro _ ⟨y,⟨hy,h⟩,rfl⟩
    obtain ⟨x,e,k⟩ := c.backward y
    exact ⟨x, ⟨k _ hy, e.offset.symm ▸ h⟩, (c.echo e).rect_word o hD ha⟩

end LatticeModifications.Terrain
end OAI.NumberTheory.Langlands
