module

public import OAI.Analysis.QuasiAdditive
import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Matching

/-!
# Equivalences from approximate sections

A matching gives an equivalence between equally sized finite abelian groups. It is near
the forward map when that map is approximately additive and the backward map is a near
section. The construction uses the matching theorem in Schanuel.MomentPacking.Matching.
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis

section

variable {X Y : Type} [Finite X] [Finite Y] [AddCommGroup X] [AddCommGroup Y]
variable (h : Nat.card X = Nat.card Y) (f : X → Y) (g : Y → X)

include h in
private lemma matching :
    ∃ e : X ≃ Y, ∃ c : X → Y, ∀ x, e x = f (x - g (c x)) + c x := by
  obtain ⟨t⟩ := Finite.card_eq.mp h
  let p : X × Y ≃ Y × X :=
    { toFun := fun (x,y) ↦ (f (x - g y) + y, x - g y)
      invFun := fun (z,w) ↦ (w + g (-f w + z), -f w + z)
      left_inv := by intro (x,y); simp
      right_inv := by intro (z,w); simp }
  obtain ⟨e, c, he⟩ := MomentPacking.exists_matching_perm (p.trans (t.symm.prodCongr t))
  exact ⟨e.trans t, c, fun x ↦ t.eq_symm_apply.mp (he x)⟩

/-- Straighten f to an equivalence, using g as an approximate section. -/
def straighten : X ≃ Y :=
  (matching h f g).choose

end

variable {ι : Type} {s : Scale ι}
variable {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, Finite (Y i)]
  [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable (h : ∀ i, Nat.card (X i) = Nat.card (Y i))
variable {f : ∀ i, X i → Y i} {g : ∀ i, Y i → X i}
variable (hf : s.QuasiAdditive f) (hg : s.Near (fun i y ↦ f i (g i y)) (fun _ y ↦ y))

include hf hg

lemma near_straighten :
    s.Near (fun i x ↦ straighten (h i) (f i) (g i) x) f := by
  choose c hc using fun i ↦ (matching (h i) (f i) (g i)).choose_spec
  let w (i : ι) (x : X i) := x - g i (c i x)
  have hz := hf.map_add w (fun i x ↦ g i (c i x))
  simp only [w, sub_add_cancel] at hz
  exact (hz.trans (((Scale.Near.refl (fun i x ↦ f i (w i x))).add
    (hg.comp_right c)).congr_right (fun i x ↦ (hc i x).symm))).symm

lemma quasi_straighten :
    s.QuasiAdditive (fun i x ↦ straighten (h i) (f i) (g i) x) :=
  (near_straighten h hf hg).symm.quasi hf

lemma near_straighten_symm :
    s.Near (fun i y ↦ (straighten (h i) (f i) (g i)).symm y) g :=
  ((quasi_straighten h hf hg).symm.map_near
    (((near_straighten h hf hg).comp_right g).trans hg).symm).congr_right
      (fun _ _ ↦ Equiv.symm_apply_apply ..)

end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
