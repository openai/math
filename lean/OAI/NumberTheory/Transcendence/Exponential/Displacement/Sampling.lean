module

public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Probes
public import OAI.NumberTheory.Transcendence.Arith.Often
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Span

/-!
# Interpolation and positive proportions

From a moving coefficient `i` get one fixed motion test (integer polynomial
on square matrices) enabling interpolation samples and positive-density padding
redundancy in displacement models.

Given a representation over a (typically finite) field passing this test at
even a **single** Galois element, we:

* use the redundancy locus in point space for that element (or more precisely
  for translation by its action matrix) to choose a sample;
* show that **each** sampled point has redundancy for a positive density of
  Galois elements (using bounded-degree interpolation in action-matrix space).

Needed is only that the field characteristic regime allows interpolation,
namely field size greater than `J` plus a constant. Density is uniform in the
field, representation and `J`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness

open Matrix MvPolynomial PolyAction Arith

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}

variable {R S : Type} [CommRing R] [CommRing S]
variable (i : Fin H.e)

/-- Success open in a pair of points. -/
def success (z z' : Coord ι ν → R) : R :=
  (aeval z H.goodPoly * aeval z' H.goodPoly) *
    (aeval z (H.u i) * aeval z' H.d - aeval z' (H.u i) * aeval z H.d)

private lemma mapAE {τ : Type*} (f : R →+* S) (z : τ → R) (p : MvPolynomial τ ℤ) :
    f (aeval z p) = aeval (f ∘ z) p :=
  AlgHom.congr_fun (comp_aeval z f.toIntAlgHom) p

private lemma degreeMap {τ : Type*} (f : R →+* S) (p : MvPolynomial τ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

lemma map_success (f : R →+* S) (z z' : Coord ι ν → R) :
    f (H.success i z z') = H.success i (f ∘ z) (f ∘ z') := by
  simp only [success, map_mul, map_sub, mapAE]

variable {k : Type} [Field k]

lemma good_of_success {z z' : Coord ι ν → k} (h : H.success i z z' ≠ 0) :
    H.Good z ∧ H.Good z' ∧
      aeval z (H.u i) / aeval z H.d ≠ aeval z' (H.u i) / aeval z' H.d := by
  unfold success at h
  obtain ⟨hg,hn⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hne,hne'⟩ := mul_ne_zero_iff.mp hg
  have hz := H.good_of_aeval_ne hne
  have hz' := H.good_of_aeval_ne hne'
  exact ⟨hz,hz',mt (div_eq_div_iff hz.d_ne hz'.d_ne).mp (sub_ne_zero.mp hn)⟩

/-! ### Vary point -/

/-- Success polynomial in base point `z` for `z' = translate z g`. -/
def pointPoly (g : Matrix ι ι R) : MvPolynomial (Coord ι ν) R :=
  H.success i X (translate X (g.map C))

omit [DecidableEq ι] [Fintype ν] in
private lemma evalShift (z : Coord ι ν → R) (g : Matrix ι ι R) :
    eval z ∘ translate X (g.map C) = translate z g := by
  rw [map_translate]
  congr 1
  · ext; simp
  · ext; simp

lemma eval_pointPoly (z : Coord ι ν → R) (g : Matrix ι ι R) :
    eval z (H.pointPoly i g) = H.success i z (translate z g) := by
  rw [pointPoly, map_success, evalShift, show eval z ∘ X = z by ext; simp]

lemma exists_pointPoly_ne :
    ∃ i, ∃ g ∈ G, H.pointPoly i g.val ≠ 0 := by
  obtain ⟨i,g,hg,hm⟩ := H.moves
  have hx : aeval x H.goodPoly ≠ 0 :=
    (map_ne_zero_iff _ (H.indep.restrictScalars Int.cast_injective)).mpr H.goodPoly_ne
  refine ⟨i,g,hg,?_⟩
  unfold pointPoly success
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · apply ne_zero_of_map (f := eval x)
    rw [mapAE, show eval x ∘ X = x by ext; simp]
    exact hx
  · apply ne_zero_of_map (f := eval (translate x g⁻¹.val))
    rw [mapAE, evalShift, ← translate_mul, Units.inv_mul, translate_one]
    exact hx
  · apply ne_zero_of_map (f := eval x)
    simp only [map_sub, map_mul, mapAE, evalShift, show eval x ∘ X = x by ext; simp]
    exact sub_ne_zero.mpr hm

private def unknownMat : Matrix ι ι (MvPolynomial (ι × ι) R) :=
  .of fun i j => X (i,j)

private lemma specPointPoly (g : Matrix ι ι R) :
    MvPolynomial.map (aeval (R:=ℤ) (fun ij => g ij.1 ij.2)).toRingHom
        (H.pointPoly i unknownMat) =
      H.pointPoly i g := by
  unfold pointPoly
  rw [map_success, map_translate, show MvPolynomial.map _ ∘ X = X from
    funext (fun _ => MvPolynomial.map_X _ _)]
  congr 2
  ext i j : 2
  simp [unknownMat]

lemma exists_test :
    ∃ (i : Fin H.e) (f : MvPolynomial (ι × ι) ℤ),
      (∃ g ∈ G, aeval (fun ij => g.val ij.1 ij.2) f ≠ 0) ∧
      (∀ {k : Type} [Field k] (g : Matrix ι ι k),
        aeval (fun ij => g ij.1 ij.2) f ≠ 0 → H.pointPoly i g ≠ 0) := by
  obtain ⟨i,g,hg,hn⟩ := H.exists_pointPoly_ne
  obtain ⟨d,hd⟩ : ∃ d, coeff d (H.pointPoly i g.val) ≠ 0 := by
    by_contra! h
    apply hn
    ext d
    change coeff d (H.pointPoly i g.val) = coeff d 0
    rw [h, coeff_zero_apply]
  refine ⟨i, coeff d (H.pointPoly i unknownMat), ⟨g,hg,?_⟩, ?_⟩
  · erw [← H.specPointPoly i g.val, coeff_map_apply] at hd
    exact hd
  · intro k _ g' h e
    have : coeff d (H.pointPoly i g') = 0 := by rw [e, coeff_zero_apply]
    erw [← H.specPointPoly i g', coeff_map_apply] at this
    exact h this

lemma exists_margin :
    ∃ d : ℕ, ∀ {k : Type} [Field k] (g : Matrix ι ι k), H.pointPoly i g ≠ 0 →
      ∀ J, d + J < Nat.card k →
      ∃ pt : Mon (Coord ι ν) J → Coord ι ν → k, H.Sample pt ∧
        ∀ j, H.success i (pt j) (translate (pt j) g) ≠ 0 := by
  use (H.pointPoly i (unknownMat (R:=ℤ))).totalDegree
  intro k _ g hn J hj
  have hdeg : (H.pointPoly i g).totalDegree + J < Nat.card k := by
    rw [← H.specPointPoly i g]
    exact lt_of_le_of_lt (Nat.add_le_add_right (degreeMap _ _) J) hj
  obtain ⟨pt,hpt,hb⟩ := exists_basis_evalVec (span_evalVec_open _ hn (Or.inr hdeg))
  simp only [Set.mem_ofPred, eval_pointPoly] at hpt
  exact ⟨pt, ⟨fun j => (H.good_of_success i (hpt j)).1, hb⟩, hpt⟩

/-! ### Vary action matrix -/

private def matPoly (z z' : Coord ι ν → R) : MvPolynomial (ι × ι) R :=
  H.success i (C ∘ z) (translate (C ∘ z') unknownMat)

private lemma evalMatPoly (z z' : Coord ι ν → R) (g : Matrix ι ι R) :
    eval (fun ij => g ij.1 ij.2) (H.matPoly i z z') =
      H.success i z (translate z' g) := by
  rw [matPoly, map_success, map_translate]
  congr 1
  · ext; simp
  · congr 1
    · ext; simp
    · ext; simp [unknownMat]

private lemma exists_matPolyDegree :
    ∃ d, ∀ {k : Type} [Field k] (z z' : Coord ι ν → k),
      (H.matPoly i z z').totalDegree ≤ d := by
  let p := H.matPoly i (X (R:=ℤ) ∘ Sum.inl) (X ∘ Sum.inr)
  use p.totalDegree
  intro k _ z z'
  let f := (aeval (R:=ℤ) (Sum.elim z z')).toRingHom
  have hp : MvPolynomial.map f p = H.matPoly i z z' := by
    unfold p matPoly
    rw [map_success, map_translate]
    congr 1
    · ext t : 1; simp [f]
    · congr 1
      · ext t : 1; simp [f]
      · ext s t : 2; simp [unknownMat]
  rw [← hp]
  exact degreeMap _ _

private lemma left_cover (d : ℕ)
    (hd : ∀ z z' : Coord ι ν → k, (H.matPoly i z z').totalDegree ≤ d)
    {Γ : Type} [Group Γ] (ρ : Γ →* GL ι k) (z : Coord ι ν → k) (σ₀ : Γ)
    (hn : H.success i z (translate z (ρ σ₀).val) ≠ 0) :
    ∃ τ : Mon (ι × ι) d → Γ, ∀ σ, ∃ j,
      H.success i z (translate z (ρ ((τ j * σ)⁻¹)).val) ≠ 0 := by
  obtain ⟨τ,hτ⟩ := exists_eval_sample
    (fun σ (ij : ι × ι) => (ρ (σ⁻¹)).val ij.1 ij.2) d
  use τ
  intro σ
  by_contra! hz
  specialize hτ _ (hd z (translate z (ρ σ⁻¹).val))
  simp only [evalMatPoly, ← translate_mul, ← Units.val_mul, ← map_mul, ← _root_.mul_inv_rev] at hτ
  exact hn (by simpa using hτ hz (σ₀⁻¹ * σ⁻¹))

open MeasureTheory
open scoped Often

private lemma oftenLeftCover {α : Type} [Fintype α] [Nonempty α]
    (Γ : Subgroup GQ) (ho : IsOpen (Γ : Set GQ))
    (s : Set Γ) (hs : IsClopen s)
    (h : ∃ τ : α → Γ, ∀ σ, ∃ j, τ j * σ ∈ s) :
    Often ((↑(Γ.index * Fintype.card α) : ℝ)⁻¹) (fun σ => ∃ h : σ ∈ Γ, (⟨σ,h⟩ : Γ) ∈ s) := by
  obtain ⟨τ,hτ⟩ := h
  let t := Subtype.val '' s
  let pre (j : α) := ((τ j).val * ·) ⁻¹' t
  refine ⟨t, ⟨(Γ.isClosed_of_isOpen ho).isClosedMap_subtype_val _ hs.isClosed,
    ho.isOpenMap_subtype_val _ hs.isOpen⟩, ?_, ?_⟩
  · have hsub : (Γ : Set GQ) ⊆ ⋃ j, pre j := by
      intro σ hσ
      obtain ⟨j,hj⟩ := hτ ⟨σ,hσ⟩
      exact Set.mem_iUnion.mpr ⟨j,_,hj,rfl⟩
    rw [Nat.cast_mul, mul_inv, ← div_eq_mul_inv, div_le_iff₀' (by positivity),
      ← Often.mass_subgroup Γ ho]
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le pre).trans ?_)
    simp [Measure.real_def, pre, measure_preimage_mul]
  · rintro _ ⟨σ,hσ,rfl⟩
    exact ⟨_,hσ⟩

/-! ### Motion test -/

def Passes (K : IntermediateField ℚ ℂ) (C J : ℕ)
    (ρ : GK K →* GL ι k) : Prop :=
  ∃ (pt : Mon (Coord ι ν) J → Coord ι ν → k) (i : Fin H.e), H.Sample pt ∧
    ∀ j, Often (C : ℝ)⁻¹ fun σ => ∃ h : σ ∈ GK K,
      H.success i (pt j) (translate (pt j) (ρ ((⟨σ,h⟩ : GK K)⁻¹)).val) ≠ 0

/-- A fixed motion test suffices for sampled positive proportions. -/
lemma motion_test (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ (f : MvPolynomial (ι × ι) ℤ) (d D : ℕ),
      (∃ g ∈ G, aeval (fun ij => g.val ij.1 ij.2) f ≠ 0) ∧
      (∀ {k : Type} [Field k] (ρ : GK K →* GL ι k),
        IsLocallyConstant ρ →
        (∃ σ, aeval (fun ij => (ρ σ).val ij.1 ij.2) f ≠ 0) →
        ∀ C J, D ≤ C → d + J < Nat.card k → H.Passes K C J ρ) := by
  obtain ⟨i,f,hf,hpoly⟩ := H.exists_test
  obtain ⟨d,hs⟩ := H.exists_margin i
  obtain ⟨d',hd⟩ := H.exists_matPolyDegree i
  refine ⟨f,d,(GK K).index * Fintype.card (Mon (ι × ι) d'),hf,?_⟩
  rintro k _ ρ hl ⟨σ,hσ⟩ C J hC hJ
  obtain ⟨pt,hpt,hne⟩ := hs _ (hpoly _ hσ) J hJ
  refine ⟨pt,i,hpt,?_⟩
  intro j
  let t := {g : GL ι k | H.success i (pt j) (translate (pt j) g.val) ≠ 0}
  have hl' : IsLocallyConstant (ρ ∘ Inv.inv) := hl.comp_continuous continuous_inv
  have hc : IsClopen ((ρ ∘ Inv.inv) ⁻¹' t) := ⟨⟨hl' tᶜ⟩, hl' t⟩
  refine (oftenLeftCover _ (isOpen_GK K) _ hc (H.left_cover i d' hd ρ _ σ (hne j))).mono ?_
    (fun _ => id)
  have : 0 < (GK K).index := by rw [index_GK]; exact Module.finrank_pos
  exact inv_anti₀ (by positivity) (by exact_mod_cast hC)

end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
