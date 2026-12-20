module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Empty

/-!
# Bits, readings, gates

Addresses are always ℕ. Gate multiplication is composition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

abbrev TapeBits := ℕ → Bool

/-- Agreement on addresses. -/
def Agree (I : Set ℕ) (x y : TapeBits) : Prop := ∀ i ∈ I, x i = y i

/-- A map based on I and doing nothing outside. -/
structure Based (f : TapeBits → TapeBits) (I : Set ℕ) : Prop where
  out (w) {i} : i ∉ I → f w i = w i
  agree ⦃x y⦄ : Agree I x y → Agree I (f x) (f y)

variable {I J : Set ℕ}

lemma Based.mono {f : TapeBits → TapeBits} (h : Based f I) (hij : I ⊆ J) : Based f J where
  out w _ hi := h.out w (fun hi' => hi (hij hi'))
  agree _ _ e i hi := by
    by_cases hm : i ∈ I
    · exact h.agree (fun _ hj => e _ (hij hj)) _ hm
    · rw [h.out _ hm, h.out _ hm]; exact e i hi

lemma Based.id (I : Set ℕ) : Based id I where
  out _ _ _ := rfl
  agree _ _ h := h

lemma Based.comp {f g : TapeBits → TapeBits} (h : Based f I) (k : Based g I) :
    Based (f ∘ g) I where
  out w _ hi := (h.out _ hi).trans (k.out w hi)
  agree _ _ e := h.agree (k.agree e)

lemma Based.symm {f : Equiv.Perm TapeBits} (h : Based f I) : Based f.symm I where
  out w i hi := by simpa using (h.out (f.symm w) hi).symm
  agree x y e := by
    classical
    let z : TapeBits := fun i => if i ∈ I then f.symm x i else y i
    have zx : Agree I z (f.symm x) := fun _ hi => ite_eq_left hi
    have fy : f z = y := by
      funext i
      by_cases hi : i ∈ I
      · rw [h.agree zx i hi, f.apply_symm_apply, e i hi]
      · rw [h.out z hi]
        exact ite_eq_right hi
    rw [← fy, f.symm_apply_apply]
    exact fun _ hi => (zx _ hi).symm

/-- Permutation local to some finite set. -/
structure Gate where
  perm : Equiv.Perm TapeBits
  finite : ∃ I : Finset ℕ, Based perm I

namespace Gate

instance : CoeFun Gate (fun _ => TapeBits → TapeBits) := ⟨fun g => g.perm⟩

abbrev On (g : Gate) (I : Set ℕ) : Prop := Based g I

variable {g h : Gate}

@[ext] theorem ext (e : ∀ w, g w = h w) : g = h := by
  cases g; cases h; congr; exact Equiv.ext e

instance : One Gate := ⟨⟨1, ∅, Based.id _⟩⟩

instance : Mul Gate where
  mul g h := ⟨g.perm * h.perm, by
    obtain ⟨A,ha⟩ := g.finite
    obtain ⟨B,hb⟩ := h.finite
    refine ⟨A ∪ B, ?_⟩
    rw [Finset.coe_union]
    exact (ha.mono Set.subset_union_left).comp (hb.mono Set.subset_union_right)⟩

instance : Inv Gate where
  inv g := ⟨g.perm⁻¹, by obtain ⟨I,h⟩ := g.finite; exact ⟨I,h.symm⟩⟩

instance : Group Gate where
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  mul_assoc _ _ _ := ext fun _ => rfl
  inv_mul_cancel g := ext fun w => g.perm.symm_apply_apply w

@[simp] theorem one_apply (w : TapeBits) : (1 : Gate) w = w := rfl

@[simp] theorem mul_apply (g h : Gate) (w : TapeBits) : (g * h) w = g (h w) := rfl

@[simp] theorem inv_apply_apply (g : Gate) (w : TapeBits) : g⁻¹ (g w) = w :=
  g.perm.symm_apply_apply w

@[simp] theorem apply_inv_apply (g : Gate) (w : TapeBits) : g (g⁻¹ w) = w :=
  g.perm.apply_symm_apply w

@[simp] lemma on_one (I : Set ℕ) : (1 : Gate).On I := Based.id I

lemma On.mul (hg : g.On I) (hh : h.On I) : (g * h).On I := hg.comp hh

lemma On.inv (hg : g.On I) : g⁻¹.On I := hg.symm

end Gate
end OAI.NumberTheory.ShaFiniteness
