module
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Deck group for modular lambda

The upper left entry is congruent to one modulo four, fixing the sign of
the matrix. The covering property leaves the labeling of the cusps open.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
open scoped MatrixGroups
open CongruenceSubgroup UpperHalfPlane

private lemma even_product {a b : ℤ} (ha : (a : ZMod 2) = 0) (hb : (b : ZMod 2) = 0) :
    (a : ZMod 4) * b = 0 := by
  rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb
  exact mul_dvd_mul ha hb

private lemma entry11 {g : SL(2, ℤ)} (hg : g ∈ Γ(2)) (h : (g 0 0 : ZMod 4) = 1) :
    (g 1 1 : ZMod 4) = 1 := by
  rcases Gamma_mem.mp hg with ⟨_, h1, h2, _⟩
  have := congrArg (fun z : ℤ => (z : ZMod 4)) g.property
  rwa [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_mul, even_product h1 h2,
    sub_zero, Int.cast_one, h, one_mul] at this

def Deck : Subgroup SL(2, ℤ) where
  carrier := {g | g ∈ Γ(2) ∧ (g 0 0 : ZMod 4) = 1}
  one_mem' := by simp
  mul_mem' {f g} hf hg := by
    refine ⟨Γ(2).mul_mem hf.1 hg.1, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Int.cast_add, Int.cast_mul, Int.cast_mul,
      even_product (Gamma_mem.mp hf.1).2.1 (Gamma_mem.mp hg.1).2.2.1, add_zero,
      hf.2, hg.2, one_mul]
  inv_mem' {g} hg := by
    refine ⟨Γ(2).inv_mem hg.1, ?_⟩
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact entry11 hg.1 hg.2

lemma mem_deck (g : SL(2, ℤ)) :
    g ∈ Deck ↔ g ∈ Γ(2) ∧ (g 0 0 : ZMod 4) = 1 := .rfl

lemma deck_entry11 {g : SL(2, ℤ)} (h : g ∈ Deck) : (g 1 1 : ZMod 4) = 1 :=
  entry11 h.1 h.2

instance : Deck.FiniteIndex :=
  Subgroup.finiteIndex_of_le (H := Γ(2) ⊓ Γ(4)) fun _g hg => ⟨hg.1, (Gamma_mem.mp hg.2).1⟩

def M : Deck :=
  ⟨ModularGroup.T ^ (2 : ℤ), ModularGroup_T_pow_mem_Gamma 2 2 (dvd_refl _), by
    rw [ModularGroup.coe_T_zpow]; simp⟩

lemma coe_M_smul (τ : ℍ) : ((M • τ : ℍ) : ℂ) = τ + 2 := by
  change ((ModularGroup.T ^ (2 : ℤ) • τ : ℍ) : ℂ) = _
  rw [modular_T_zpow_smul]; simp [add_comm]

abbrev CompactRegion := { τ : ℍ // ‖(τ : ℂ)‖ ≤ 4 ∧ 3/4 ≤ τ.im }

def high (z : ℂ) : ℝ := max ‖z‖ (max ‖z‖⁻¹ ‖z - 1‖⁻¹)

structure Lambda (l : ℍ → ℂ) : Prop where
  hol : DifferentiableOn ℂ (l ∘ ofComplex) {z | 0 < z.im}
  ne_zero (τ : ℍ) : l τ ≠ 0
  ne_one (τ : ℍ) : l τ ≠ 1
  surj (z : ℂ) : z ≠ 0 → z ≠ 1 → ∃ τ, l τ = z
  fiber (τ υ : ℍ) : l τ = l υ ↔ ∃ g : Deck, g • τ = υ
  cusp (g : SL(2, ℤ)) : ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, ∀ τ : ℍ,
    1/2 ≤ τ.im → a * τ.im ≤ Real.log (high (l (g • τ))) + C
  free (g : Deck) (τ : ℍ) : g • τ = τ → g = 1
  der_ne (τ : ℍ) : deriv (l ∘ ofComplex) (τ : ℂ) ≠ 0
  qcov (S : Set ℂ) (hS : ∀ z, z ∈ S ↔ z ≠ 0 ∧ z ≠ 1) :
    IsQuotientCoveringMap
      (fun τ => (⟨l τ, (hS _).mpr ⟨ne_zero _, ne_one _⟩⟩ : S)) Deck

def ExistsLambda : Prop := ∃ l, Lambda l

lemma Lambda.invar {l : ℍ → ℂ} (h : Lambda l) (g : Deck) (τ : ℍ) : l (g • τ) = l τ :=
  ((h.fiber _ _).mpr ⟨g, rfl⟩).symm

lemma Lambda.continuous {l : ℍ → ℂ} (h : Lambda l) : Continuous l := by
  have : Continuous ((l ∘ ofComplex) ∘ UpperHalfPlane.coe) :=
    h.hol.continuousOn.comp_continuous continuous_coe fun τ => τ.im_pos
  simpa [Function.comp_def] using this

lemma isCompact_region :
    IsCompact {τ : ℍ | ‖(τ : ℂ)‖ ≤ 4 ∧ 3/4 ≤ τ.im} := by
  rw [isEmbedding_coe.isCompact_iff]
  convert! (isCompact_closedBall (0 : ℂ) 4).inter_right
    (isClosed_le (f := fun _ => (3/4 : ℝ)) continuous_const Complex.continuous_im)
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_closedBall,
    dist_zero_right]
  constructor
  · rintro ⟨τ, h, rfl⟩; exact h
  · exact fun h => ⟨⟨z, lt_of_lt_of_le (by norm_num) h.2⟩, h, rfl⟩

instance : CompactSpace CompactRegion := isCompact_iff_compactSpace.mp isCompact_region

def regionI : CompactRegion := ⟨I, by norm_num, by norm_num⟩

def regionTranslate : CompactRegion := ⟨M • I, by
  rw [coe_M_smul]
  exact le_trans (norm_add_le ..) (by norm_num), by
  change 3/4 ≤ Complex.im _
  rw [coe_M_smul]; norm_num⟩

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
