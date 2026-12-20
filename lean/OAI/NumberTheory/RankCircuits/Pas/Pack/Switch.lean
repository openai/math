/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Residue
public import OAI.NumberTheory.RankCircuits.Pas.Board.Mask

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA HX

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} {s : Obs G}
variable {S A : Obj.{0}}

lemma hrotate_symm (σ : HPerm S) (f : S ⟶ᵢ A) :
    hrotate σ⁻¹ (hrotate σ f) = f := by standardize; ext; simp

lemma hsplice_twice (c : Swatch S) (f g : S ⟶ᵢ A) :
    hsplice c (hsplice c f g) (hsplice c g f) = f := by
  standardize; funext i; cases h : c i <;> simp [splice,h]

variable [HIdx S]

lemma fits_hrotate (σ : HPerm S) (f : S ⟶ᵢ A) :
    Fits (zRot σ) f (hrotate σ f) := by
  standardize
  intro i j h; simp only [Matrix.of_apply] at h
  split at h
  · subst j; rfl
  · contradiction

lemma fits_splice (c : Swatch S) (f g : S ⟶ᵢ A) :
    Fits (zMask c) g (hsplice c f g) := by
  apply fits_mask; intro i h; rw [hsplice_apply, ite_eq_left h]

lemma fits_toggle (c : Swatch S) (f g : S ⟶ᵢ A) :
    Fits (zMask (toggle c)) f (hsplice c f g) := by
  apply fits_mask; intro i h; rw [hsplice_apply, ite_eq_right]
  standardize with h; simpa using h


namespace Board

def switch (b : Board S X) (c : Swatch S) : (X ×ₕ X).End :=
  ((b.mask (toggle c)).copair (b.mask c)).pair
    ((b.mask c).copair (b.mask (toggle c)))

lemma switch_apply (b : Board S X) (c : Swatch S) (v : (X ×ₕ X).El s) :
    b.switch c v =
      (b.mask (toggle c) v.fst + b.mask c v.snd).pair
        (b.mask c v.fst + b.mask (toggle c) v.snd) := by simp [switch]

namespace Covers
variable {b : Board S X} {ok} (h : b.Covers ok)
include h

lemma switch_comp (c : Swatch S) :
    (b.switch c).comp (b.switch c) = Hom.id _ := by
  have e (x : X.El ⊤) : b.mask c x + b.mask (toggle c) x = x := by
    rw [← Hom.add_apply,h.mask_add_toggle,Hom.one_apply]
  apply Hom.ext
  intro v
  rw [Hom.comp_apply, switch_apply,switch_apply,Hom.id_apply]
  simp only [Obj.El.fst_pair,Obj.El.snd_pair,Hom.apply_add, ← Hom.mul_apply,
    h.toggle_mask,h.mask_toggle,h.mask_idem,Hom.zero_apply,
    add_zero,zero_add]
  rw [add_comm _ (b.mask c v.fst), e,e,Obj.El.eta]


lemma switch_twice (c : Swatch S) (v : (X ×ₕ X).El s) :
    b.switch c (b.switch c v) = v := by
  rw [← Hom.comp_apply,h.switch_comp,Hom.id_apply]

def switchIso (c : Swatch S) : (X ×ₕ X).Aut :=
  ⟨b.switch c, Hom.bijective_of_inverse _ (h.switch_twice c) (h.switch_twice c)⟩

lemma rot_inv (σ : HPerm S) :
    b.rot σ⁻¹ = (b.rot σ)⁻¹ := by
  symm; rw [inv_eq_iff_mul_eq_one]
  apply Obj.Iso.hom_injective
  rw [Obj.Iso.hom_mul,Obj.Iso.hom_one,h.rot_hom,h.rot_hom,
    ← h.mul (h.ok_rot _) (h.ok_rot _), zRot_mul_inv,h.one]


-- Exact packing at the subspace level.
theorem pack_sub [Testable S] [Nonempty S] (hl : G.Mod (hlog (hcard S)))
    {U : (S ⟶ᵢ A) → X.Sub} (hu : Legal U)
    (hc : ∀ ⦃P f g⦄, zHt P = 0 → Fits P f g → (b.seat P).image (U f) ≤ U g)
    (f : S ⟶ᵢ A) :
    (U f).dim = rexpect (HDist.unif S) (fun s => (U (iconst S (f s))).dim) := by
  refine pack_exact (F := fun g => (U g).dim) hl (by legal) ?_ ?_ f
  · have hp (σ : HPerm S) (g : S ⟶ᵢ A) :
        (U g).dim ≤ (U (hrotate σ g)).dim := by
      rw [← (b.rot σ).dim_image (U g), h.rot_hom]
      exact Obj.Sub.dim_mono (hc (zHt_rot _) (fits_hrotate σ g))
    intro σ g
    exact le_antisymm ((hp σ⁻¹ _).trans_eq (by rw [hrotate_symm])) (hp σ g)
  · intro c
    have hp (g k : S ⟶ᵢ A) :
        (U g).dim + (U k).dim ≤
          (U (hsplice c g k)).dim + (U (hsplice c k g)).dim := by
      rw [← Obj.Sub.dim_prod, ← Obj.Sub.dim_prod,
        ← (h.switchIso c).dim_image ((U g).prod (U k))]
      apply Obj.Sub.dim_mono
      rw [Hom.image_le_iff]
      intro v hv
      change Obj.Sub.contains _ (b.switch c v)
      rw [switch_apply, Obj.Sub.mem_prod,Obj.El.fst_pair,Obj.El.snd_pair]
      rw [Obj.Sub.mem_prod] at hv

      exact ⟨Obj.Sub.add_mem _
        (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_toggle c g k)) hv.1)
        (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_splice c g k)) hv.2),
        Obj.Sub.add_mem _
        (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_splice c k g)) hv.1)
        (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_toggle c k g)) hv.2)⟩
    intro g k
    exact le_antisymm ((hp _ _).trans_eq (by rw [hsplice_twice,hsplice_twice])) (hp g k)

end Covers
end Board
end OAI.NumberTheory.RankCircuits.Pas
