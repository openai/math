module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Extension
import OAI.NumberTheory.Transcendence.Groups.RSys.Gen
import OAI.NumberTheory.Transcendence.Groups.RSys.Rect

/-!
# Extensions of the unit: matrices

Calculations for affine matrices, the extension sequence, extension morphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open Function (Injective Surjective)

variable {n : Type}

def affVec (x : n → ℂ) (p : ℂ) : n ⊕ Unit → ℂ := Sum.elim x (fun _ => p)

@[simp] lemma affVec_left (x : n → ℂ) (p : ℂ) (i : n) : affVec x p (.inl i) = x i := rfl
@[simp] lemma affVec_right (x : n → ℂ) (p : ℂ) (i : Unit) : affVec x p (.inr i) = p := rfl

lemma affVec_eta (z : n ⊕ Unit → ℂ) :
    affVec (z ∘ Sum.inl) (z (.inr ())) = z :=
  funext fun i => by cases i <;> rfl

lemma affVec_surj (z : n ⊕ Unit → ℂ) :
    ∃ x p, affVec x p = z := ⟨_, _, affVec_eta z⟩

@[simp] lemma affVec_inj {x y : n → ℂ} {p q : ℂ} :
    affVec x p = affVec y q ↔ x = y ∧ p = q :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), congrFun h (.inr ())⟩,
    by rintro ⟨rfl,rfl⟩; rfl⟩

@[simp] lemma affVec_zero : affVec (0 : n → ℂ) 0 = 0 := affVec_eta 0

lemma affVec_add (x y : n → ℂ) (p q : ℂ) :
    affVec x p + affVec y q = affVec (x+y) (p+q) :=
  funext fun i => by cases i <;> rfl

lemma affVec_smul (c : ℂ) (x : n → ℂ) (p : ℂ) :
    c • affVec x p = affVec (c • x) (c * p) :=
  funext fun i => by cases i <;> rfl

lemma affVec_split (x : n → ℂ) (p : ℂ) :
    affVec x p = affVec x 0 + p • affVec 0 1 := by
  rw [affVec_smul, affVec_add, smul_zero, mul_one, zero_add, add_zero]

lemma twist_affVec (σ : GalC) (x : n → ℂ) (p : ℂ) :
    twist σ (affVec x p) = affVec (twist σ x) (σ p) :=
  funext fun i => by cases i <;> rfl

variable [Fintype n]

lemma affMat_mulVec (A : Matrix n n ℂ) (u x : n → ℂ) (p : ℂ) :
    affMat A u *ᵥ affVec x p = affVec (A *ᵥ x + p • u) p := by
  have h : replicateCol Unit u *ᵥ (fun _ => p) = p • u := by
    ext i; simp [mulVec, dotProduct, mul_comm]
  rw [affMat, affVec, fromBlocks_mulVec_sumElim, h, zero_mulVec, one_mulVec, zero_add]
  rfl

def affProj (n : Type) : Matrix Unit (n ⊕ Unit) ℂ :=
  fromCols 0 1

lemma affProj_mulVec (z : n ⊕ Unit → ℂ) :
    affProj n *ᵥ z = z ∘ Sum.inr := by
  rw [affProj, fromCols_mulVec, zero_mulVec, one_mulVec, zero_add]

lemma surjective_affProj : Surjective (affProj n).mulVec :=
  fun x => ⟨affVec 0 (x ()), affProj_mulVec _⟩

omit [Fintype n] in
lemma twist_affProj (σ : GalC) : twist σ (affProj n) = affProj n := by
  ext i j
  cases j with
  | inl _ => exact map_zero σ
  | inr _ => exact map_one σ

variable [DecidableEq n]

def affIncl (n : Type) [DecidableEq n] : Matrix (n ⊕ Unit) n ℂ :=
  fromRows 1 0

lemma affIncl_mulVec (x : n → ℂ) : affIncl n *ᵥ x = affVec x 0 := by
  rw [affIncl, fromRows_mulVec, one_mulVec, zero_mulVec]
  rfl

lemma injective_affIncl : Injective (affIncl n).mulVec := fun x y e =>
  (affVec_inj.mp (by rwa [← affIncl_mulVec, ← affIncl_mulVec])).1

lemma exact_affIncl_affProj :
    Function.Exact (affIncl n).mulVec (affProj n).mulVec := by
  intro z
  obtain ⟨x,p,rfl⟩ := affVec_surj z
  rw [affProj_mulVec]
  constructor
  · intro h
    have hp : p = 0 := congrFun h ()
    exact ⟨x, by rw [hp, affIncl_mulVec]⟩
  · rintro ⟨y,h⟩
    rw [← h, affIncl_mulVec]
    rfl

omit [Fintype n] in
lemma twist_affIncl (σ : GalC) : twist σ (affIncl n) = affIncl n := by
  ext i j
  cases i with
  | inl i =>
    change σ ((1 : Matrix n n ℂ) i j) = (1 : Matrix n n ℂ) i j
    rw [Matrix.one_apply]
    split
    · exact map_one σ
    · exact map_zero σ
  | inr _ => exact map_zero σ

lemma glAffine_mulVec (A : GL n ℂ) (u x : n → ℂ) (p : ℂ) :
    (glAffine A u).val *ᵥ affVec x p = affVec (A.val *ᵥ x + p • u) p :=
  affMat_mulVec ..

lemma twist_glAffine (σ : GalC) (A : GL n ℂ) (u : n → ℂ) :
    twist σ (glAffine A u) = glAffine (twist σ A) (twist σ u) := by
  refine Units.ext (Matrix.ext ?_)
  rintro (i|i) (j|j)
  · rfl
  · rfl
  · exact map_zero σ
  · exact map_one σ

lemma affIncl_comm (A : GL n ℂ) (u : n → ℂ) :
    affIncl n * A.val = (glAffine A u).val * affIncl n := by
  refine Matrix.mulVec_injective (funext fun x => ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec, affIncl_mulVec, affIncl_mulVec, glAffine_mulVec,
    zero_smul, add_zero]

lemma affProj_mul (A : GL n ℂ) (u : n → ℂ) :
    affProj n * (glAffine A u).val = affProj n := by
  refine Matrix.mulVec_injective (funext fun z => ?_)
  obtain ⟨x,p,rfl⟩ := affVec_surj z
  rw [← mulVec_mulVec, glAffine_mulVec, affProj_mulVec, affProj_mulVec]
  rfl

/-- Translation component test (image of the last unit vector). -/
def affOffset (G : GL (n ⊕ Unit) ℂ) : n → ℂ :=
  (G.val *ᵥ affVec 0 1) ∘ Sum.inl

lemma eq_glAffine {G : GL (n ⊕ Unit) ℂ} {A : GL n ℂ}
    (hi : affIncl n * A.val = G.val * affIncl n)
    (hp : affProj n * G.val = affProj n) :
    G = glAffine A (affOffset G) := by
  have h : G.val *ᵥ affVec 0 1 = affVec (affOffset G) 1 := by
    funext j
    cases j with
    | inl _ => rfl
    | inr j =>
      have e : affProj n *ᵥ (G.val *ᵥ affVec 0 1) = affProj n *ᵥ affVec 0 1 := by
        rw [mulVec_mulVec, hp]
      rw [affProj_mulVec, affProj_mulVec] at e
      exact congrFun e j
  refine Units.ext (Matrix.mulVec_injective (funext fun z => ?_))
  obtain ⟨x,p,rfl⟩ := affVec_surj z
  rw [glAffine_mulVec, affVec_split x, mulVec_add, mulVec_smul, h, ← affIncl_mulVec,
    mulVec_mulVec, ← hi, ← mulVec_mulVec, affIncl_mulVec, affVec_smul, affVec_add,
    mul_one, zero_add]

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (V : RSys K I n) (u : n → ℂ) (t : I → n → ℂ)

lemma dR_affIncl : V.dR (V.affineExtension u t) (affIncl n) = affIncl n :=
  gl_mul_inv_eq.mpr (affIncl_comm ..).symm

lemma dR_affProj : (V.affineExtension u t).dR (unit K I) (affProj n) = affProj n := by
  rw [dR, unit_P, Units.val_one, Matrix.one_mul, affineExtension_P_inv, affProj_mul]

lemma hom_affIncl : V.IsHom (V.affineExtension u t) (affIncl n) where
  rat σ _ := twist_affIncl σ
  rat_dR := by rw [dR_affIncl]; exact fun σ _ => twist_affIncl σ
  comm _ := affIncl_comm ..

lemma hom_affProj : (V.affineExtension u t).IsHom (unit K I) (affProj n) where
  rat σ _ := twist_affProj σ
  rat_dR := by rw [dR_affProj]; exact fun σ _ => twist_affProj σ
  comm i := by rw [affineExtension_T, unit_T, Units.val_one, Matrix.one_mul, affProj_mul]

lemma affineExtension_jump (σ : GalC) :
    (V.affineExtension u t).jump σ =
      glAffine (V.jump σ) (u - (V.jump σ).val *ᵥ twist σ u) := by
  rw [jump, affineExtension_P_inv, affineExtension_P, twist_glAffine, glAffine_mul, jump,
    twist_neg, twist_matrix_mulVec, mulVec_neg, mulVec_mulVec, sub_eq_add_neg, add_comm _ u]
  rfl

/-- The adapted-frame criterion: standard inclusion and projection are
morphisms with the standard de Rham matrices. -/
structure Adapted (E : RSys K I (n ⊕ Unit)) (V : RSys K I n) : Prop where
  incl : V.IsHom E (affIncl n)
  proj : E.IsHom (unit K I) (affProj n)
  dR_incl : V.dR E (affIncl n) = affIncl n
  dR_proj : E.dR (unit K I) (affProj n) = affProj n

lemma adapted_affineExtension : (V.affineExtension u t).Adapted V :=
  ⟨hom_affIncl .., hom_affProj .., dR_affIncl .., dR_affProj ..⟩

variable {V u t}

lemma Adapted.eq_affineExtension {E : RSys K I (n ⊕ Unit)} (h : E.Adapted V) :
    E = V.affineExtension (affOffset E.P⁻¹) (fun i => affOffset (E.T i)) := by
  apply RSys.ext
  · apply inv_injective
    rw [affineExtension_P_inv]
    apply eq_glAffine
    · have hi := h.dR_incl
      rw [dR, Matrix.mul_assoc] at hi
      rw [eq_gl_inv_mul]
      exact hi
    · have hp := h.dR_proj
      rwa [dR, unit_P, Units.val_one, Matrix.one_mul] at hp
  funext i
  have hp := h.proj.comm i
  rw [unit_T, Units.val_one, Matrix.one_mul] at hp
  exact eq_glAffine (h.incl.comm i) hp

variable {W : RSys K I n} {v : n → ℂ} {t' : I → n → ℂ}
variable {F : GL n ℂ}

lemma dR_glAffine :
    (V.affineExtension u t).dR (W.affineExtension v t')
      (glAffine F (v - F.val *ᵥ u)).val =
      (glAffine (W.P * F * V.P⁻¹) 0).val := by
  rw [dR, affineExtension_P_inv, affineExtension_P,
    ← Units.val_mul, ← Units.val_mul]
  rw [mul_assoc, glAffine_mul, add_sub_cancel, glAffine_mul, add_neg_cancel, mul_assoc]

lemma hom_glAffine (hf : V.IsHom W F.val)
    (hr : IsRationalPoint ℚ (v - F.val *ᵥ u))
    (ht : ∀ i, t' i = F.val *ᵥ t i + (v - F.val *ᵥ u) -
      (W.T i).val *ᵥ (v - F.val *ᵥ u)) :
    (V.affineExtension u t).IsHom (W.affineExtension v t')
      (glAffine F (v - F.val *ᵥ u)).val where
  rat := by
    apply isRationalPoint_gl_iff.mp
    intro σ hσ
    rw [twist_glAffine, hr σ hσ, isRationalPoint_gl_iff.mpr hf.rat σ hσ]
  rat_dR := by
    have hd : IsRationalPoint K (W.P * F * V.P⁻¹) :=
      isRationalPoint_gl_iff.mpr hf.rat_dR
    rw [dR_glAffine]
    apply isRationalPoint_gl_iff.mp
    intro σ hσ
    rw [twist_glAffine, twist_zero, hd σ hσ]
  comm i := by
    rw [affineExtension_T, affineExtension_T, ← Units.val_mul, ← Units.val_mul,
      glAffine_mul, glAffine_mul, ht i, add_sub_cancel]
    have e : F * V.T i = W.T i * F := Units.ext (hf.comm i)
    rw [e]

lemma push_centered (hf : V.IsHom W F.val) (u v : n → ℂ) (i : I) :
    F.val *ᵥ (u - (V.T i).val *ᵥ u) + (v - F.val *ᵥ u) -
      (W.T i).val *ᵥ (v - F.val *ᵥ u) = v - (W.T i).val *ᵥ v := by
  rw [mulVec_sub, mulVec_mulVec, hf.comm, mulVec_sub, mulVec_mulVec]
  abel

lemma hom_centeredExtension (hf : V.IsHom W F.val)
    (hr : IsRationalPoint ℚ (v - F.val *ᵥ u)) :
    (V.centeredExtension u).IsHom (W.centeredExtension v)
      (glAffine F (v - F.val *ᵥ u)).val :=
  hom_glAffine hf hr (fun i => (push_centered hf u v i).symm)

end RSys
end OAI.NumberTheory.Transcendence.Groups
