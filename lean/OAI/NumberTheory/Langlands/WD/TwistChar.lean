module

public import OAI.NumberTheory.Langlands.WD.Dual
public import OAI.NumberTheory.Langlands.FRep.TwistMore
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Twisting by a character
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

theorem ext_r {A B : WD k W} (h : A.r = B.r) (hN : HEq A.N B.N) : A = B := by
  cases A
  cases B
  cases h
  cases hN
  rfl

variable (A B : WD k W)
  (χ ψ : W →* k) (hχ : IsOpen (χ.ker : Set W)) (hψ : IsOpen (ψ.ker : Set W))

section
omit [CharZero k]

omit [WeilDegree W] in
theorem isOpen_ker_one : IsOpen ((1 : W →* k).ker : Set W) :=
  by simp

include hχ hψ in
theorem isOpen_ker_mul : IsOpen ((χ * ψ).ker : Set W) := by
  apply Subgroup.isOpen_of_mem_nhds _
  apply Filter.mem_of_superset ((hχ.inter hψ).mem_nhds ⟨χ.ker.one_mem, ψ.ker.one_mem⟩)
  rintro g ⟨hx, hy⟩
  change χ g * ψ g = 1
  rw [show χ g = 1 from hx, show ψ g = 1 from hy, one_mul]

include hχ in
theorem isOpen_ker_invChar : IsOpen ((FRep.invChar χ).ker : Set W) :=
  hχ.preimage continuous_inv

end

section
variable {A B}

def Hom.twistChar (f : A.Hom B) : (A.twistChar χ hχ).Hom (B.twistChar χ hχ) :=
  ⟨f.r.twist χ, f.map_N⟩

@[simp] theorem Hom.twistChar_apply (f : A.Hom B) (x : A) :
    f.twistChar χ hχ x = f x := rfl

def Equiv.twistChar (e : A.Equiv B) : (A.twistChar χ hχ).Equiv (B.twistChar χ hχ) :=
  ⟨e.r.twist χ, e.map_N⟩

@[simp] theorem Equiv.twistChar_apply (e : A.Equiv B) (x : A) :
    e.twistChar χ hχ x = e x := rfl

theorem Iso.twistChar : A.Iso B → (A.twistChar χ hχ).Iso (B.twistChar χ hχ)
  | ⟨e⟩ => (e.twistChar χ hχ).iso

end

theorem twistChar_one : A.twistChar 1 isOpen_ker_one = A :=
  ext_r (FRep.twist_one A.r) HEq.rfl

theorem twistChar_congr (h : χ = ψ) : A.twistChar χ hχ = A.twistChar ψ hψ := by
  subst h
  rfl

theorem twistChar_twistChar :
    (A.twistChar χ hχ).twistChar ψ hψ =
      A.twistChar (ψ * χ) (isOpen_ker_mul _ _ hψ hχ) :=
  ext_r (FRep.twist_twist A.r χ ψ) HEq.rfl

@[simp] theorem twistChar_invChar :
    (A.twistChar χ hχ).twistChar (FRep.invChar χ) (isOpen_ker_invChar _ hχ) = A :=
  ext_r (FRep.twist_invChar A.r χ) HEq.rfl

theorem iso_twistChar_iff : (A.twistChar χ hχ).Iso (B.twistChar χ hχ) ↔ A.Iso B :=
  ⟨fun h => by simpa using h.twistChar _ (isOpen_ker_invChar _ hχ), Iso.twistChar _ _⟩

theorem twistChar_prod :
    (A.prod B).twistChar χ hχ = (A.twistChar χ hχ).prod (B.twistChar χ hχ) := rfl

theorem twistChar_zero : (0 : WD k W).twistChar χ hχ = 0 :=
  ext_r (FRep.twist_zero χ) HEq.rfl

theorem tensor_twistChar_twistChar :
    (A.twistChar χ hχ).tensor (B.twistChar ψ hψ) =
      (A.tensor B).twistChar (χ * ψ) (isOpen_ker_mul _ _ hχ hψ) :=
  ext_r (FRep.tensor_twist_twist A.r B.r χ ψ) HEq.rfl

theorem tensor_twistChar :
    A.tensor (B.twistChar χ hχ) = (A.tensor B).twistChar χ hχ :=
  ext_r (FRep.tensor_twist A.r B.r χ) HEq.rfl

theorem twistChar_tensor :
    (A.twistChar χ hχ).tensor B = (A.tensor B).twistChar χ hχ :=
  ext_r (FRep.twist_tensor A.r B.r χ) HEq.rfl

theorem dual_twistChar :
    (A.twistChar χ hχ).dual =
      A.dual.twistChar (FRep.invChar χ) (isOpen_ker_invChar _ hχ) :=
  ext_r (FRep.dual_twist A.r χ) HEq.rfl

theorem linHom_twistChar_same :
    (A.twistChar χ hχ).linHom (B.twistChar χ hχ) = A.linHom B :=
  ext_r (FRep.linHom_twist_same A.r B.r χ) HEq.rfl

/-- Line of a character. -/
@[instance_reducible]
def line : WD k W := (1 : WD k W).twistChar χ hχ

@[simp] theorem r_line : (line χ hχ).r = FRep.line χ := rfl
@[simp] theorem N_line : (line χ hχ).N = 0 := rfl

theorem line_tensor : ((line χ hχ).tensor A).Iso (A.twistChar χ hχ) := by
  rw [line, twistChar_tensor]
  exact (one_tensor A).twistChar ..

theorem tensor_line : (A.tensor (line χ hχ)).Iso (A.twistChar χ hχ) := by
  rw [line, tensor_twistChar]
  exact (tensor_one A).twistChar ..

theorem line_tensor_line :
    ((line χ hχ).tensor (line ψ hψ)).Iso (line (χ * ψ) (isOpen_ker_mul _ _ hχ hψ)) := by
  unfold line
  rw [tensor_twistChar_twistChar]
  exact (tensor_one _).twistChar ..

theorem dual_line :
    (line χ hχ).dual.Iso (line (FRep.invChar χ) (isOpen_ker_invChar _ hχ)) := by
  unfold line
  rw [dual_twistChar]
  exact dual_one.twistChar ..

end OAI.NumberTheory.Langlands.WD
