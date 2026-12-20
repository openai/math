module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Lat

/-!
# More tower map lemmas

Endomorphism ring, and algebra on maps preserving lattices/subobjects.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness.Tower.Hom

variable {H : Stage} {M : H.Motion} {T S R : Tower M}

@[simp] theorem comp_zero (g : S ⟶ₜ R) : g.comp (0 : T ⟶ₜ S) = 0 := by ext; simp

@[simp] theorem zero_comp (f : T ⟶ₜ S) : (0 : S ⟶ₜ R).comp f = 0 := rfl

theorem comp_add (g : S ⟶ₜ R) (f f' : T ⟶ₜ S) :
    g.comp (f+f') = g.comp f + g.comp f' := by ext; simp

theorem add_comp (g g' : S ⟶ₜ R) (f : T ⟶ₜ S) :
    (g+g').comp f = g.comp f + g'.comp f := rfl

theorem comp_sum {ι : Type*} (g : S ⟶ₜ R) (f : ι → T ⟶ₜ S) (s : Finset ι) :
    g.comp (∑ i ∈ s, f i) = ∑ i ∈ s, g.comp (f i) := by ext; simp

theorem sum_comp {ι : Type*} (g : ι → S ⟶ₜ R) (s : Finset ι) (f : T ⟶ₜ S) :
    (∑ i ∈ s, g i).comp f = ∑ i ∈ s, (g i).comp f := by ext; simp


instance : Ring (T ⟶ₜ T) where
  one := T.id
  mul := comp
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  left_distrib := comp_add
  right_distrib := add_comp
  zero_mul := zero_comp
  mul_zero := comp_zero

@[simp] theorem one_apply (x : T) : (1 : T ⟶ₜ T) x = x := rfl

@[simp] theorem mul_apply (f g : T ⟶ₜ T) (x : T) : (f * g) x = f (g x) := rfl


namespace Sends

variable {L L' : T.Lat} {K K' : S.Lat} {f g : T ⟶ₜ S}

theorem mono (h : f.Sends L K) (hL : L' ≤ L) (hK : K ≤ K') : f.Sends L' K' :=
  fun _ hx => hK (h (hL hx))

theorem comp {N : R.Lat} {g : S ⟶ₜ R}
    (k : g.Sends K N) (h : f.Sends L K) : (g.comp f).Sends L N :=
  fun _ hx => k (h hx)

@[simp] theorem id : T.id.Sends L L := fun _ hx => hx

@[simp] theorem one : (1 : T ⟶ₜ T).Sends L L := id

theorem mul {f g : T ⟶ₜ T} {L'' : T.Lat}
    (h : f.Sends L' L'') (k : g.Sends L L') : (f*g).Sends L L'' :=
  h.comp k

@[simp] theorem zero : (0 : T ⟶ₜ S).Sends L K := fun _ _ => K.zero_mem

theorem neg (h : f.Sends L K) : (-f).Sends L K := fun _ hx => K.neg_mem (h hx)

theorem add (h : f.Sends L K) (k : g.Sends L K) : (f+g).Sends L K :=
  fun _ hx => K.add_mem (h hx) (k hx)

theorem sub (h : f.Sends L K) (k : g.Sends L K) : (f-g).Sends L K :=
  fun _ hx => K.sub_mem (h hx) (k hx)

end Sends

namespace Carries

variable {L L' : T.Sub} {K K' : S.Sub} {f g : T ⟶ₜ S}

theorem mono (h : f.Carries L K) (hL : L' ≤ L) (hK : K ≤ K') : f.Carries L' K' :=
  fun _ hx => hK (h (hL hx))

theorem comp {N : R.Sub} {g : S ⟶ₜ R}
    (k : g.Carries K N) (h : f.Carries L K) : (g.comp f).Carries L N :=
  fun _ hx => k (h hx)

@[simp] theorem id : T.id.Carries L L := fun _ hx => hx

@[simp] theorem one : (1 : T ⟶ₜ T).Carries L L := id

theorem mul {f g : T ⟶ₜ T} {L'' : T.Sub}
    (h : f.Carries L' L'') (k : g.Carries L L') : (f*g).Carries L L'' :=
  h.comp k

@[simp] theorem zero : (0 : T ⟶ₜ S).Carries L K := fun _ _ => K.zero_mem

theorem neg (h : f.Carries L K) : (-f).Carries L K := fun _ hx => K.neg_mem (h hx)

theorem add (h : f.Carries L K) (k : g.Carries L K) : (f+g).Carries L K :=
  fun _ hx => K.add_mem (h hx) (k hx)

theorem sub (h : f.Carries L K) (k : g.Carries L K) : (f-g).Carries L K :=
  fun _ hx => K.sub_mem (h hx) (k hx)

end Carries

end OAI.NumberTheory.ShaFiniteness.Tower.Hom
