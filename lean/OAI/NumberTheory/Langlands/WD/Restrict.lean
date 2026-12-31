module

public import OAI.NumberTheory.Langlands.WD.TwistChar

/-!
# Restriction of pairs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable {W' W'' : Type}
  [Group W'] [TopologicalSpace W'] [WeilDegree W']
  [Group W''] [TopologicalSpace W''] [WeilDegree W'']
  (A B : WD k W) (f : W' →* W) (hf : Compatible f)

section
variable {A B}

def Hom.restrict (g : A.Hom B) : (A.comp f hf).Hom (B.comp f hf) :=
  ⟨g.r.restrict f, g.map_N⟩

@[simp] theorem Hom.restrict_apply (g : A.Hom B) (x : A) : g.restrict f hf x = g x := rfl

def Equiv.restrict (e : A.Equiv B) : (A.comp f hf).Equiv (B.comp f hf) :=
  ⟨e.r.restrict f, e.map_N⟩

@[simp] theorem Equiv.restrict_apply (e : A.Equiv B) (x : A) : e.restrict f hf x = e x := rfl

theorem Iso.comp : A.Iso B → (A.comp f hf).Iso (B.comp f hf)
  | ⟨e⟩ => (e.restrict f hf).iso

end

theorem comp_comp (j : W'' →* W') (hj : Compatible j) :
    (A.comp f hf).comp j hj = A.comp (f.comp j) (hf.comp hj) := rfl

theorem comp_id : A.comp (.id W) Compatible.id = A := rfl

theorem comp_zero : (0 : WD k W).comp f hf = 0 := rfl

theorem comp_one : (1 : WD k W).comp f hf = 1 := rfl

theorem comp_prod : (A.prod B).comp f hf = (A.comp f hf).prod (B.comp f hf) := rfl

theorem comp_tensor : (A.tensor B).comp f hf = (A.comp f hf).tensor (B.comp f hf) := rfl

theorem comp_pi {ι : Type} [Finite ι] (X : ι → WD k W) :
    (pi X).comp f hf = pi fun i => (X i).comp f hf := rfl

theorem comp_twistChar (χ : W →* k) (hχ : IsOpen (χ.ker : Set W)) :
    (A.twistChar χ hχ).comp f hf =
      (A.comp f hf).twistChar (χ.comp f) (hχ.preimage hf.continuous) := rfl

theorem comp_line (χ : W →* k) (hχ : IsOpen (χ.ker : Set W)) :
    (line χ hχ).comp f hf = line (χ.comp f) (hχ.preimage hf.continuous) := rfl

theorem comp_dual : A.dual.comp f hf = (A.comp f hf).dual :=
  ext_r (FRep.comp_dual A.r f) HEq.rfl

theorem comp_scale (a : k) : (A.scale a).comp f hf = (A.comp f hf).scale a := rfl

theorem comp_ofZero (X : FRep k W) (h : X.OpenKer) :
    (ofZero X h).comp f hf = ofZero (X.comp f) (h.comp f hf.continuous) := rfl

theorem comp_linHom : (A.linHom B).comp f hf = (A.comp f hf).linHom (B.comp f hf) := by
  refine ext (A →ₗ[k] B) ?_ (fun _ => rfl)
  intro g p
  change B.r.ρ (f g) ∘ₗ p ∘ₗ A.r.ρ (f g)⁻¹ = B.r.ρ (f g) ∘ₗ p ∘ₗ A.r.ρ (f g⁻¹)
  rw [map_inv f]

end OAI.NumberTheory.Langlands.WD
