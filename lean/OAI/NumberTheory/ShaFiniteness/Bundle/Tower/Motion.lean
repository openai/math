module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage

/-!
# Semilinear motion

Suffix translation in hot bars needn't itself be a morphism. It can
carry an action on the ambient category; here is the exact coherence
we use. `M.Semi s X Y f` means semilinear over the twist by time s;
equivalently a morphism from `twist s X`, or one to `twist (-s) Y`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj

structure Motion (H : Stage) where
  /-- Positive volume scale for this tower theory. -/
  unit : ℝ
  pos : 0 < unit
  Semi : ℝ → (X Y : H.Obj) → (X → Y) → Prop
  zero {X Y f} : Semi 0 X Y f ↔ IsHom X Y f
  comp {s t X Y Z f g} : Semi s X Y f → Semi t Y Z g →
    Semi (s+t) X Z (fun x => g (f x))
  tw (s : ℝ) (X : H.Obj) : H.Mark X
  push (s) (X) : Semi s X ⟨_, tw s X⟩ (fun x => x)
  pull (s) (X) : Semi (-s) ⟨_, tw s X⟩ X (fun x => x)
  tw_adm (s) (X) (U) : H.adm (tw s X) U ↔ H.adm X.mark U
  tw_wt (s) (X) : H.wt (tw s X) ⊤ = X.vol


def trivialMotion (H : Stage) (u : ℝ) (hu : 0 < u) : H.Motion where
  unit := u
  pos := hu
  Semi _ X Y := IsHom X Y
  zero := .rfl
  comp hf hg := hg.comp hf
  tw _ X := X.mark
  push _ X := IsHom.id X
  pull _ X := IsHom.id X
  tw_adm _ _ _ := .rfl
  tw_wt _ _ := rfl

namespace Motion

variable {H : Stage} {X Y Z : H.Obj} {M : H.Motion} {s : ℝ}

@[implicit_reducible] def twist (M : H.Motion) (s : ℝ) (X : H.Obj) : H.Obj :=
  ⟨X, M.tw s X⟩

@[simp] theorem vol_twist : (M.twist s X).vol = X.vol := M.tw_wt s X

theorem twist_cut {P : X → Prop} :
    (M.twist s X).IsCut P ↔ X.IsCut P :=
  ⟨fun ⟨U,h⟩ => ⟨⟨_, (M.tw_adm ..).mp U.adm⟩, h⟩,
   fun ⟨U,h⟩ => ⟨⟨_, (M.tw_adm ..).mpr U.adm⟩, h⟩⟩

theorem Semi.pre {g} (hg : M.Semi s Y Z g) {f} (hf : IsHom X Y f) :
    M.Semi s X Z (fun x => g (f x)) :=
  zero_add s ▸ M.comp (M.zero.mpr hf) hg

theorem Semi.post {f} (hf : M.Semi s X Y f) {g} (hg : IsHom Y Z g) :
    M.Semi s X Z (fun x => g (f x)) :=
  add_zero s ▸ M.comp hf (M.zero.mpr hg)


theorem as_src {f} : M.Semi s X Y f ↔ IsHom (M.twist s X) Y f :=
  ⟨fun h => M.zero.mp (neg_add_cancel s ▸ without_expected_type M.comp (M.pull s X) h),
   fun h => (M.push s X).post h⟩

theorem as_tgt {f} : M.Semi s X Y f ↔ IsHom X (M.twist (-s) Y) f :=
  ⟨fun h => M.zero.mp (add_neg_cancel s ▸ without_expected_type M.comp h (M.push (-s) Y)),
   fun h => by simpa only [neg_neg] using (M.pull (-s) Y).pre h⟩

theorem of_inj {f : X → Y} (g : Y ⟶ₒ Z) (hg : Function.Injective g)
    (h : M.Semi s X Z (fun x => g (f x))) : M.Semi s X Y f :=
  as_src.mpr (IsHom.of_comp_injective g hg (as_src.mp h))

theorem of_surj {g : Y → Z} (f : X ⟶ₒ Y) (hf : Function.Surjective f)
    (h : M.Semi s X Z (fun x => g (f x))) : M.Semi s Y Z g :=
  as_tgt.mpr (IsHom.of_comp_surjective f hf (as_tgt.mp h))

theorem Semi.prod {f g} (hf : M.Semi s X Y f) (hg : M.Semi s X Z g) :
    M.Semi s X (Y ×ₒ Z) (fun x => (f x, g x)) :=
  as_src.mpr ((as_src.mp hf).prod (as_src.mp hg))


theorem Semi.pi {ι : Type} [Finite ι] {A : ι → H.Obj} {f : X → H.pi A}
    (h : ∀ i, M.Semi s X (A i) (fun x => f x i)) :
    M.Semi s X (H.pi A) f :=
  as_src.mpr (IsHom.pi fun i => as_src.mp (h i))

theorem Semi.image {f} (hf : M.Semi s X Y f) {P} (h : X.IsCut P) :
    Y.IsCut (fun y => ∃ x, P x ∧ f x = y) :=
  twist_cut.mp (h.image (as_tgt.mp hf))

theorem Semi.vol_eq {f} (hf : M.Semi s X Y f) (h : Function.Bijective f) :
    X.vol = Y.vol := by
  simpa using Hom.vol_eq (f := ⟨_, as_src.mp hf⟩) h

end Motion
end OAI.NumberTheory.ShaFiniteness.Stage
