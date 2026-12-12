module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PrimitivePeriodFamilies
import OAI.NumberTheory.Transcendence.IteratedPeriods.HorizontalTensorOperations
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.Algebra.Module.LocalizedModule.Int

/-!
# Horizontal comparison for locally presented period systems

The differential equation passes to any local period presentation. For the
gluing step, the coefficients descend from principal opens by clearing
powers of the localization parameters.
-/

noncomputable section
open Matrix Filter Topology KaehlerDifferential

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

variable {K : IntermediateField ℚ ℂ} {A : Type} [CommRing A] [Algebra K A]
  {T n : Type} [TopologicalSpace T] [Fintype n]
  {x : T → A →ₐ[K] ℂ} {C : T → Matrix n n ℂ} {ω : Matrix n n Ω[A⁄K]}

private lemma exists_localized_disk (γ : AnalyticDisk K A) (f : A) (hf : γ.point 0 f ≠ 0)
    (t : ℂ → T) (ht : ContinuousAt t 0) (he : ∀ᶠ z in 𝓝 0, x (t z) = γ.point z) :
    ∃ (δ : AnalyticDisk K (Localization.Away f)) (u : ℂ → {t // x t f ≠ 0}),
      ContinuousAt u 0 ∧ (∀ z, localizePoint x f (u z) = δ.point z) ∧
      (∀ᶠ z in 𝓝 0, (u z).1 = t z) ∧
      ∀ a, (fun z => γ.point z a) =ᶠ[𝓝 0] (fun z => δ.point z (algebraMap A _ a)) := by
  classical
  have hne : ∀ᶠ z in 𝓝 0, x (t z) f ≠ 0 := by
    filter_upwards [he, (γ.analytic f).continuousAt.eventually_ne hf] with z e nz
    rwa [e]
  let t' (z) := if x (t z) f ≠ 0 then t z else t 0
  have e : t =ᶠ[𝓝 0] t' := hne.mono fun _ h => (ite_eq_left h).symm
  let u (z) : {t // x t f ≠ 0} := ⟨t' z, by dsimp only [t']; split; assumption; exact hne.self_of_nhds⟩
  have he' : ∀ᶠ z in 𝓝 0, x (u z) = γ.point z := by
    filter_upwards [e, he] with z e₁ e₂
    rwa [e₁] at e₂
  have hol (b) : AnalyticAt ℂ (fun z => localizePoint x f (u z) b) 0 := by
    obtain ⟨m,a,ha⟩ := IsLocalization.Away.surj f b
    apply ((γ.analytic a).div ((γ.analytic f).pow m) (pow_ne_zero _ hf)).congr
    filter_upwards [he'] with z hz
    rw [Pi.div_apply, Pi.pow_apply, ← hz, div_eq_iff (pow_ne_zero _ (u z).2)]
    simpa only [map_mul, map_pow, localizePoint_algebraMap] using congrArg (localizePoint x f (u z)) ha.symm
  refine ⟨⟨_,hol⟩, u, (ht.congr e).codRestrict _, fun _ => rfl, e.symm, fun a => ?_⟩
  filter_upwards [he'] with z hz
  exact (congrArg (fun p => p a) hz.symm).trans (localizePoint_algebraMap x _ _ _).symm

omit [Fintype n] in
private lemma map_smul_contractDifferential (γ : AnalyticDisk K A) (f : A) (ω : Matrix n n Ω[A⁄K]) :
    (f • ω).map γ.contractDifferential = γ.point 0 f • ω.map γ.contractDifferential := by
  ext
  rw [map_apply, Matrix.smul_apply, LinearMap.map_smulₛₗ]
  rfl

private def horizontalIdeal (x : T → A →ₐ[K] ℂ) (C : T → Matrix n n ℂ) : Ideal A where
  carrier := {f | ∃ ω : Matrix n n Ω[A⁄K], ∀ (γ : AnalyticDisk K A) (t : ℂ → T),
    ContinuousAt t 0 → (∀ᶠ z in 𝓝 0, x (t z) = γ.point z) →
    ∀ i j, HasDerivAt (fun z => γ.point 0 f * C (t z) i j)
      (- (ω.map γ.contractDifferential * C (t 0)) i j) 0}
  zero_mem' := by
    refine ⟨0, fun γ t _ _ i j => ?_⟩
    have e : (0 : Matrix n n Ω[A⁄K]).map γ.contractDifferential = 0 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]
    rw [e]
    simpa using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  add_mem' := by
    rintro a b ⟨ω,h⟩ ⟨ν,g⟩
    refine ⟨ω+ν, fun γ t ht he i j => ?_⟩
    have e : (ω+ν).map γ.contractDifferential = ω.map γ.contractDifferential + ν.map γ.contractDifferential := by
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, map_add]
    rw [_root_.map_add, e, Matrix.add_mul, Matrix.add_apply, neg_add]
    simp only [add_mul]
    exact (h γ t ht he i j).add (g γ t ht he i j)
  smul_mem' := by
    rintro a b ⟨ω,h⟩
    refine ⟨a • ω, fun γ t ht he i j => ?_⟩
    rw [smul_eq_mul, _root_.map_mul, map_smul_contractDifferential, smul_mul_assoc, Matrix.smul_apply,
      smul_eq_mul, ← mul_neg]
    simp only [mul_assoc]
    exact (h γ t ht he i j).const_mul _

private lemma exists_pow_mem_horizontalIdeal_of_localization (f : A)
    {ν : Matrix n n Ω[(Localization.Away f)⁄K]}
    (h : IsHorizontalOnDisks (localizePoint x f) (fun t => C t) ν) :
    ∃ m : ℕ, f ^ m ∈ horizontalIdeal x C := by
  obtain ⟨⟨-,m,rfl⟩,hem⟩ := IsLocalizedModule.exist_integer_multiples_of_finite
    (.powers f) (KaehlerDifferential.map K K A (Localization.Away f))
    (fun i : n × n => ν i.1 i.2)
  have hm (i j) : ∃ u, KaehlerDifferential.map K K A (Localization.Away f) u =
      f ^ m • ν i j := hem (i,j)
  choose w hw using hm
  let ω := Matrix.of w
  refine ⟨m+1, f • ω, fun γ t ht he i j => ?_⟩
  rw [pow_succ', _root_.map_mul, map_smul_contractDifferential]
  by_cases hf : γ.point 0 f = 0
  · simpa [hf] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  obtain ⟨δ,u,cu,eu,ut,eδ⟩ := exists_localized_disk γ f hf t ht he
  have em : ω.map γ.contractDifferential = γ.point 0 (f ^ m) • ν.map δ.contractDifferential := by
    ext i j
    rw [map_apply, ← δ.contractDifferential_map eδ, show ω i j = w i j from rfl, hw,
      ← algebraMap_smul (Localization.Away f) (f ^ m), LinearMap.map_smulₛₗ]
    exact congrArg (· • δ.contractDifferential (ν i j)) ((eδ _).self_of_nhds.symm)
  rw [em, smul_smul, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, ← mul_neg,
    ← ut.self_of_nhds]
  refine ((h δ u cu (Eventually.of_forall eu) i j).const_mul _).congr_of_eventuallyEq ?_
  filter_upwards [ut] with z hz
  rw [hz]

private lemma exists_horizontal_of_principal_cover (s : Set A) (cover : Ideal.span s = ⊤)
    (h : ∀ f ∈ s, ∃ ν, IsHorizontalOnDisks (localizePoint x f) (fun t => C t) ν) :
    ∃ ω, IsHorizontalOnDisks x C ω := by
  have : 1 ∈ horizontalIdeal x C := by
    apply Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s cover
    rintro ⟨f,hf⟩
    obtain ⟨_,hν⟩ := h f hf
    simpa only [smul_eq_mul, mul_one] using exists_pow_mem_horizontalIdeal_of_localization f hν
  obtain ⟨ω,hw⟩ := this
  refine ⟨ω, fun γ t ht he i j => ?_⟩
  simpa using hw γ t ht he i j

variable {S : Type} [TopologicalSpace S]

private lemma exists_horizontal_pullback {B : Type} [CommRing B] [Algebra K B]
    (h : IsHorizontalOnDisks x C ω) (g : A →ₐ[K] B) {f : S → T} {y : S → B →ₐ[K] ℂ}
    (hc : Continuous f) (he : ∀ s, x (f s) = (y s).comp g) :
    ∃ ν, IsHorizontalOnDisks y (fun s => C (f s)) ν := by
  let := g.toAlgebra
  have : IsScalarTower (↥K) A B := IsScalarTower.of_algebraMap_eq' (by ext; exact (g.commutes _).symm)
  refine ⟨ω.map (KaehlerDifferential.map K K A B), fun γ s hs es => ?_⟩
  have e : (ω.map (KaehlerDifferential.map K K A B)).map γ.contractDifferential = ω.map (γ.map g).contractDifferential := by
    ext
    exact γ.contractDifferential_map (δ := γ.map g) (fun _ => .refl _ _) _
  rw [e]
  apply h _ (fun z => f (s z)) (hc.continuousAt.comp hs)
  filter_upwards [es] with z hz
  rw [he, hz]
  rfl

open Groups

variable [DecidableEq n] {X : T → RSys ⊤ HT n}

public theorem isHorizontalOnDisks_of_eventually_changeFrames {y : S → A →ₐ[K] ℂ} {Y : S → RSys ⊤ HT n}
    (h : IsHorizontalOnDisks x (fun t => (X t).P.val) ω)
    (loc : ∀ s, ∃ (f : S → T) (b : GL n ℂ), ContinuousAt f s ∧ IsRationalPoint ℚ b ∧
      ∀ᶠ r in 𝓝 s, x (f r) = y r ∧ Y r = (X (f r)).changeFrames b 1) :
    IsHorizontalOnDisks y (fun s => (Y s).P.val) ω := by
  intro γ s hs es
  obtain ⟨f,b,hf,-,eq⟩ := loc (s 0)
  have ex : ∀ᶠ z in 𝓝 0, x (f (s z)) = γ.point z := by
    filter_upwards [es, hs.eventually eq] with z hz e
    exact e.1.trans hz
  have e : (fun z => (Y (s z)).P.val) =ᶠ[𝓝 0] (fun z => (X (f (s z))).P.val * b⁻¹.val) := by
    filter_upwards [hs.eventually eq] with z e
    rw [e.2, RSys.changeFrames_P, one_mul]
    rfl
  apply ((h.hasMatrixDerivAtZero γ (fun z => f (s z)) (hf.comp hs) ex).mul_const b⁻¹.val).congr
    (h' := -(ω.map γ.contractDifferential * (Y (s 0)).P.val)) e
  have e' : (Y (s 0)).P.val = _ := e.self_of_nhds
  rw [e', Matrix.neg_mul, Matrix.mul_assoc]

/-- A period presentation from the comparison recipe admits a connection form. -/
public theorem LocalPeriodPresentation.exists_horizontal_connection {R : SystemRecipe} (h : LocalPeriodPresentation (primitivePeriodFamilies R) x X) :
    ∃ ω, IsHorizontalOnDisks x (fun t => (X t).P.val) ω := by
  induction h with
  | basic h => exact IsPrimitivePeriodFamily.fits h
  | tate | unit => exact ⟨_, IsHorizontalOnDisks.const _⟩
  | sum _ _ ih jh =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,g⟩ := jh
    exact ⟨_, h.sum g⟩
  | tens _ _ ih jh =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,g⟩ := jh
    exact ⟨_, h.tens g⟩
  | dual _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_, h.dual _⟩
  | sub _ hr _ he ih =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,hs⟩ := he
    exact ⟨_, h.mono _ _ _ hs (fun t => ((RSys.dR_eq_iff ..).mp (hr t).2).symm)⟩
  | quot _ hr _ he ih =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,hs⟩ := he
    exact ⟨_, h.epi (fun _ => Units.isUnit _) (fun _ => Units.isUnit _) _ _ _ hs
      (fun t => ((RSys.dR_eq_iff ..).mp (hr t).2).symm)⟩
  | pull _ g hc he ih =>
    obtain ⟨_,h⟩ := ih
    exact exists_horizontal_pullback h g hc he
  | branch _ loc ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_, isHorizontalOnDisks_of_eventually_changeFrames h loc⟩
  | glue s cover _ ih => exact exists_horizontal_of_principal_cover s cover ih

end OAI.NumberTheory.Transcendence.IteratedPeriods
