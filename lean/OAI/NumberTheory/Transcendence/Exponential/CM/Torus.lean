module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Basis
public import OAI.NumberTheory.Transcendence.Exponential.CM.Giant
public import OAI.NumberTheory.Transcendence.Groups.Affine.Defs

import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# CM torus

Given a CM field and rational basis (dual-action convention), we define
the rational matrix group of invertible field-linear transformations
with pair-product of eigenvalues constant across embeddings. It carries
eigen-characters over qbar and cocharacters indexed by types, also over
qbar. In the case of `GiantField`, these cocharacters, even restricted to
the Galois shifts of the distinguished type, generate the whole group.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential

open Module Matrix NumberField Groups CMType
open scoped Classical

namespace CMTorus

variable {n E : Type} [DecidableEq n] [Fintype n] [Field E] [NumberField E]
variable (b : Basis n ℚ E)

lemma regular_spectral : Regular (spectral b) := by
  -- By the rank-one expansion.
  change Regular (fun d => spectral b d)
  simp_rw [spectral_sum_rankOne]
  fun_prop

lemma regular_spectralCoord : Regular (spectralCoord b) := by
  apply regular_pi; intro x
  simp_rw [spectralCoord, embBasis_repr]
  fun_prop

/-- All matrices invertible diagonal in the splitting basis. -/
def glSpectral : ((E →+* ℂ) → ℂˣ) →* GL n ℂ :=
  MonoidHom.toHomUnits {
    toFun := fun d => spectral b (fun x => d x)
    map_one' := map_one _
    map_mul' := fun _ _ => map_mul _ _ _ }

lemma glSpectral_val (d) : (glSpectral b d).val = spectral b (fun x => d x) := rfl

lemma glSpectral_mulVec (d) (x : E →+* ℂ) :
    (glSpectral b d).val *ᵥ (x ∘ b) = (d x : ℂ) • (x ∘ b) :=
  spectral_mulVec b _ x

@[simp] lemma spectralCoord_glSpectral (d) (x) :
    spectralCoord b (glSpectral b d).val x = d x := by
  rw [glSpectral_val, spectralCoord_spectral]

lemma regular_glSpectral : Regular (glSpectral b) := by
  refine regular_units_iff.mpr ⟨?_, ?_⟩
  · exact (regular_spectral b).comp (regular_pi (fun x => (regular_apply x).units_val))
  · simp_rw [← map_inv, glSpectral_val]
    exact (regular_spectral b).comp (regular_pi (fun x => (regular_apply x).inv.units_val))

lemma exists_glSpectral_of_commute (g : GL n ℂ)
    (h : ∀ r, Commute ((dualAction b r).map Rat.cast) g.val) :
    ∃ d, glSpectral b d = g := by
  have e := spectral_of_commute b h
  have ne (x) : spectralCoord b g.val x ≠ 0 := by
    intro zero
    apply comp_basis_ne_zero b x
    rw [← one_mulVec (x ∘ b), ← g.inv_mul, ← mulVec_mulVec]
    rw [((spectral_eq_iff b).mp e x), zero, zero_smul, mulVec_zero]
  exact ⟨fun x => Units.mk0 _ (ne x), Units.ext e⟩

/-! ## Polarization torus -/

variable (E) in
/-- Abstract diagonal coordinates. -/
def balanced : Subgroup ((E →+* ℂ) → ℂˣ) where
  carrier := {d | ∀ x y, d x * d (star x) = d y * d (star y)}
  one_mem' _ _ := rfl
  mul_mem' {d e} hd he x y := by
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm, hd x y, he x y, mul_mul_mul_comm]
  inv_mem' {d} hd x y := by
    simp only [Pi.inv_apply]
    rw [← mul_inv, hd x y, mul_inv]

/-- Rational matrix model of the CM torus. -/
def torus : Subgroup (GL n ℂ) :=
  (balanced E).map (glSpectral b)

lemma mem_torus_iff (g) : g ∈ torus b ↔ ∃ d ∈ balanced E, glSpectral b d = g := Iff.rfl

lemma glSpectral_mem {d} (hd : d ∈ balanced E) :
    glSpectral b d ∈ torus b := ⟨_, hd, rfl⟩

lemma torus_equations (g) :
    g ∈ torus b ↔
      (∀ r, Commute ((dualAction b r).map Rat.cast) g.val) ∧
      ∀ x y, spectralCoord b g.val x * spectralCoord b g.val (star x) =
        spectralCoord b g.val y * spectralCoord b g.val (star y) := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨(commute_iff_mem_range b _).mpr ⟨_, (glSpectral_val b d).symm⟩, ?_⟩
    intro x y
    simp only [spectralCoord_glSpectral]
    exact congrArg Units.val (hd x y)
  · rintro ⟨hc, he⟩
    obtain ⟨d, rfl⟩ := exists_glSpectral_of_commute b g hc
    simp only [spectralCoord_glSpectral] at he
    exact glSpectral_mem _ (fun x y => Units.ext (he x y))

lemma zClosed_torus : ZClosed (torus b : Set (GL n ℂ)) := by
  change ZClosed {g | g ∈ torus b}
  simp_rw [torus_equations]
  rw [Set.ofPred_and]
  apply ZClosed.inter
  · apply zClosed_setOf_forall; intro r
    exact (regular_const.mul regular_units_val).zClosed_eq (regular_units_val.mul regular_const)
  · have reg (x) : Regular (fun g : GL n ℂ =>
        spectralCoord b g.val x * spectralCoord b g.val (star x)) :=
      (((regular_spectralCoord b).apply x).comp regular_units_val).mul
        (((regular_spectralCoord b).apply _).comp regular_units_val)
    exact zClosed_setOf_forall (fun x => zClosed_setOf_forall (fun y =>
      (reg x).zClosed_eq (reg y)))

-- Avoid ambiguous CMType.twist.
local notation "σₜ" => Groups.twist

lemma twist_glSpectral (d) (σ : GalC) :
    σₜ σ (glSpectral b d) =
      glSpectral b (fun x => σₜ σ (d (σ.symm.toRingHom.comp x))) := by
  apply Units.ext
  apply CMType.map_spectral b σ
  intro x
  dsimp only
  rw [show σ.symm.toRingHom.comp (σ.toRingHom.comp x) = x by ext; simp]
  rfl


lemma definedOver_torus [IsCMField E] : DefinedOver ℚ (torus b : Set (GL n ℂ)) := by
  rintro σ _ g ⟨d, hd, rfl⟩
  rw [twist_glSpectral]
  have h (x : E →+* ℂ) :
      σ.symm.toRingHom.comp (star x) = star (σ.symm.toRingHom.comp x) := by
    rw [star_emb, star_emb]; rfl
  apply glSpectral_mem
  intro x y
  dsimp only
  rw [h, h, ← twist_mul, ← twist_mul, hd _ (σ.symm.toRingHom.comp y)]

lemma comp_eq_of_fixes {σ : GalC} (h : Fixes σ qbar) (x : E →+* ℂ) :
    σ.toRingHom.comp x = x := by ext r; exact h (toQbar x r)

lemma equivariantOver_glSpectral : EquivariantOver qbar (glSpectral b) := by
  intro σ h d
  rw [twist_glSpectral]
  simp_rw [comp_eq_of_fixes h.symm]
  rfl

lemma equivariantOver_spectralCoord : EquivariantOver qbar (spectralCoord b) := by
  intro σ h g
  funext x
  have e := spectralCoord_map b g σ.toRingHom x
  rw [comp_eq_of_fixes h] at e
  exact e.symm

/-! ## Characters -/

/-- Eigenvalue character. -/
def eigenChar (x : E →+* ℂ) : torus b →* ℂˣ :=
  MonoidHom.toHomUnits {
    toFun := fun g => spectralCoord b g.val.val x
    map_one' := by
      change spectralCoord b (1 : GL n ℂ).val x = 1
      rw [← map_one (glSpectral b), spectralCoord_glSpectral]
      rfl
    map_mul' := by
      rintro ⟨g, d, _, rfl⟩ ⟨h, e, _, rfl⟩
      simp only [Subgroup.coe_mul, ← map_mul, spectralCoord_glSpectral]
      rfl }

lemma eigenChar_val (x g) :
    (eigenChar b x g : ℂ) = spectralCoord b g.val.val x := rfl

lemma eigenChar_glSpectral (x) {d} (hd : d ∈ balanced E) :
    eigenChar b x ⟨glSpectral b d, glSpectral_mem b hd⟩ = d x :=
  Units.ext (spectralCoord_glSpectral ..)

lemma glSpectral_eigenChar (g : torus b) :
    glSpectral b (fun x => eigenChar b x g) = g.val := by
  rcases g with ⟨g, d, hd, rfl⟩
  simp_rw [eigenChar_glSpectral b _ hd]

lemma mulVec_eq_eigenChar (g : torus b) (x : E →+* ℂ) :
    g.val.val *ᵥ (x ∘ b) = (eigenChar b x g : ℂ) • (x ∘ b) := by
  rw [← glSpectral_eigenChar b g, glSpectral_mulVec]

lemma regular_eigenChar (x) : Regular (eigenChar b x) := by
  refine regular_units_iff.mpr ⟨?_, ?_⟩
  · exact ((regular_spectralCoord b).apply x).comp regular_subtype_val.units_val
  · simp_rw [← map_inv, eigenChar_val, Subgroup.coe_inv]
    exact ((regular_spectralCoord b).apply x).comp regular_subtype_val.inv.units_val

lemma rationalOn_eigenChar (x) : RationalOn qbar (eigenChar b x) := by
  intro σ h g _ _
  apply Units.ext
  exact congrFun (equivariantOver_spectralCoord b σ h g.val) x

/-! ## Cocharacters -/

/-- Diagonal cocharacter in splitting coordinates. -/
def diagonal (p : CMType E) : ℂˣ →* ((E →+* ℂ) → ℂˣ) where
  toFun t x := t ^ p.delta x
  map_one' := by ext; simp
  map_mul' := fun t u => funext (fun _ => mul_zpow ..)

omit [NumberField E] in
lemma diagonal_apply (p : CMType E) (t x) :
    diagonal p t x = t ^ p.delta x := rfl

omit [NumberField E] in
lemma diagonal_ite (p : CMType E) (t x) :
    diagonal p t x = if x ∈ p then t else 1 := by
  rw [diagonal_apply, delta]
  split <;> simp

omit [NumberField E] in
lemma diagonal_balanced (p : CMType E) (t) : diagonal p t ∈ balanced E := by
  intro x y
  simp [diagonal_apply, ← zpow_add]

/-- Cocharacter in matrix terms. -/
def cochar (p : CMType E) : ℂˣ →* GL n ℂ :=
  (glSpectral b).comp (diagonal p)

lemma cochar_mem (p) (t) : cochar b p t ∈ torus b :=
  glSpectral_mem b (diagonal_balanced p t)

lemma eigenChar_cochar (x p t) :
    eigenChar b x ⟨cochar b p t, cochar_mem b p t⟩ = t ^ p.delta x :=
  eigenChar_glSpectral b x (diagonal_balanced p t)

lemma cochar_mulVec (p t) (x : E →+* ℂ) :
    (cochar b p t).val *ᵥ (x ∘ b) = (diagonal p t x : ℂ) • (x ∘ b) :=
  glSpectral_mulVec ..

lemma regular_cochar (p) : Regular (cochar b p) := by
  suffices h : Regular (diagonal p) from (regular_glSpectral b).comp h
  exact regular_pi (fun x => regular_id.zpow _)

lemma equivariantOver_cochar (p) : EquivariantOver qbar (cochar b p) := by
  suffices h : EquivariantOver qbar (diagonal p) from (equivariantOver_glSpectral b).comp h
  intro σ _ t
  funext x
  exact twist_zpow σ t _


/-! ## Generation -/

private lemma balanced_log {d} (hd : d ∈ balanced E) (p : CMType E) :
    ∃ f : (E →+* ℂ) → ℂ, ∃ t, (∀ x, f x + f (star x) = t) ∧
      (∀ x, Complex.exp (f x) = d x) := by
  obtain ⟨x₀⟩ : Nonempty (E →+* ℂ) := inferInstance
  let t := Complex.log (d x₀ * d (star x₀))
  refine ⟨fun x => if x ∈ p then Complex.log (d x) else t - Complex.log (d (star x)),
    t, fun x => ?_, fun x => ?_⟩
  · by_cases x ∈ p <;> simp [*]
  · have e : Complex.exp t = d x * d (star x) :=
      (Complex.exp_log (mul_ne_zero (d _).ne_zero (d _).ne_zero)).trans
        (congrArg Units.val (hd x₀ x))
    dsimp only
    split
    · exact Complex.exp_log (d _).ne_zero
    · rw [Complex.exp_sub, Complex.exp_log (d _).ne_zero, e,
        mul_div_cancel_right₀ _ (d _).ne_zero]

end CMTorus
namespace GiantField

open CMTorus
variable {n : Type} [DecidableEq n] [Fintype n]
variable (G : GiantField) (b : Basis n ℚ G.K)

/-- Every set containing the identity, stable under right multiplication
by the distinguished cocharacters, contains the whole torus. -/
lemma torus_induction (s : Set (GL n ℂ)) (one : 1 ∈ s)
    (step : ∀ h ∈ s, ∀ g u, h * cochar b (G.giant.shift g) u ∈ s) :
    (torus b : Set (GL n ℂ)) ⊆ s := by
  let e (z : ℂ) := Units.mk0 _ (Complex.exp_ne_zero z)
  let p (f : (G.K →+* ℂ) → ℂ) :=
    ∀ z, ∀ h ∈ s, h * glSpectral b (fun x => e (f x * z)) ∈ s
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨f, t, hf, hfd⟩ := balanced_log hd G.giant
  suffices hp : p f by
    have h := hp 1 1 one
    have he : (fun x => e (f x * 1)) = d := by funext x; rw [mul_one]; exact Units.ext (hfd x)
    rwa [one_mul, he] at h
  clear hfd hd d
  have sp := G.mem_span_shift f t hf
  clear hf
  induction sp using Submodule.span_induction with
  | mem f he =>
    obtain ⟨g, rfl⟩ := he
    intro z h hh
    have he : (fun x => e ((G.giant.shift g).indicator ℂ x * z)) =
        CMTorus.diagonal (G.giant.shift g) (e z) := by
      funext x
      apply Units.ext
      rw [CMTorus.diagonal_apply, Units.val_zpow_eq_zpow_val]
      exact Complex.exp_int_mul _ _
    dsimp only; rw [he]
    exact step h hh g _
  | zero =>
    intro z h hh
    have hz : (fun _ : G.K →+* ℂ => e 0) = 1 := funext (fun _ => Units.ext Complex.exp_zero)
    simpa [hz] using hh
  | add f f' _ _ ih ih' =>
    intro z h hh
    have he : (fun x => e ((f + f') x * z)) =
        (fun x => e (f x * z)) * (fun x => e (f' x * z)) := by
      funext x
      rw [Pi.add_apply, add_mul]
      exact Units.ext (Complex.exp_add ..)
    rw [he, map_mul, ← mul_assoc]
    exact ih' _ _ (ih _ _ hh)
  | smul a f _ ih =>
    intro z h hh
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm a]
    exact ih _ _ hh

end GiantField

namespace CMTorus

/-! ## Similitudes

Polarizations need not respect the chosen CM action. Only
nonvanishing on conjugate eigenlines is required.
-/

variable {n E : Type} [DecidableEq n] [Fintype n] [Field E] [NumberField E]
variable (b : Basis n ℚ E)

lemma pair_product_of_similitude (F : Matrix n n ℂ) (d : (E →+* ℂ) → ℂˣ) (u : ℂ)
    (sim : (glSpectral b d).valᵀ * F * (glSpectral b d).val = u • F)
    (x : E →+* ℂ) (ne : ⇑(star x) ∘ b ⬝ᵥ F *ᵥ (x ∘ b) ≠ 0) :
    (d x : ℂ) * d (star x) = u := by
  apply mul_right_cancel₀ ne
  let M := (glSpectral b d).val
  calc
    _ = (M *ᵥ (⇑(star x) ∘ b)) ⬝ᵥ F *ᵥ (M *ᵥ (x ∘ b)) := by
      rw [glSpectral_mulVec, glSpectral_mulVec, mulVec_smul,
        dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul]
    _ = (⇑(star x) ∘ b) ⬝ᵥ (Mᵀ * F * M) *ᵥ (x ∘ b) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (⇑(star x) ∘ b), vecMul_transpose]
    _ = _ := by rw [sim, smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma mem_torus_of_similitude (g : GL n ℂ)
    (comm : ∀ r, Commute ((dualAction b r).map Rat.cast) g.val)
    (F : Matrix n n ℂ) (ne : ∀ x : E →+* ℂ, ⇑(star x) ∘ b ⬝ᵥ F *ᵥ (x ∘ b) ≠ 0) (u : ℂ)
    (sim : g.valᵀ * F * g.val = u • F) :
    g ∈ torus b := by
  obtain ⟨d, rfl⟩ := exists_glSpectral_of_commute b g comm
  have pair (x) := pair_product_of_similitude b F d u sim x (ne x)
  exact glSpectral_mem _ (fun x y => Units.ext ((pair x).trans (pair y).symm))

lemma eq_cochar_of_similitude (g : GL n ℂ)
    (comm : ∀ r, Commute ((dualAction b r).map Rat.cast) g.val)
    (F : Matrix n n ℂ) (ne : ∀ x : E →+* ℂ, ⇑(star x) ∘ b ⬝ᵥ F *ᵥ (x ∘ b) ≠ 0) (u : ℂˣ)
    (sim : g.valᵀ * F * g.val = (u : ℂ) • F)
    (p : CMType E)
    (anti : ∀ x ∉ p, g.val *ᵥ (x ∘ b) = x ∘ b) :
    g = cochar b p u := by
  obtain ⟨d, rfl⟩ := exists_glSpectral_of_commute b g comm
  apply congrArg (glSpectral b)
  have one (x) (hx : x ∉ p) : d x = 1 := by
    apply Units.ext
    apply smul_left_injective ℂ (comp_basis_ne_zero b x)
    dsimp only
    rw [← glSpectral_mulVec, anti x hx, Units.val_one, one_smul]
  funext x
  rw [diagonal_ite]
  split
  · rename_i hx
    have pair : d x * d (star x) = u :=
      Units.ext (pair_product_of_similitude b F d _ sim x (ne x))
    rwa [one (star x) (by simp [hx]), mul_one] at pair
  · exact one _ ‹_›

end CMTorus
end OAI.NumberTheory.Transcendence.Exponential
