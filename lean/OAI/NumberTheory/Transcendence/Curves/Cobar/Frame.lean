module

public import OAI.NumberTheory.Transcendence.Curves.Cobar.Rank
public import OAI.NumberTheory.Transcendence.Curves.Cobar.RealizationSpec
public import OAI.NumberTheory.Transcendence.Curves.Paths.BarSpec
public import OAI.NumberTheory.Transcendence.Curves.Scheme.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps

/-!
# Basis criterion via paths

Here we assemble realization frames, assuming as input the de Rham classes on the
raw cell and the integration formula.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory Matrix AlgebraicGeometry
open Module (Basis finrank)

/-! ## Linear algebra of realizations -/

namespace OAI.NumberTheory.Transcendence.Cell

open Groups

variable {k : Type} [Field k] {X : Cell (SchFT k)} {s : k →+* ℂ} {i : ℤ} {I : Type}

/-- Vectors of periods, obtained using a rational functional. -/
def rationalPeriods (s : k →+* ℂ) (d : I → X.HD i) : Submodule ℚ (I → ℂ) where
  carrier := {v | ∃ (u : X.HB (Sp.pt s) ℚ i →ₗ[ℚ] ℚ) (w : X.HB (Sp.pt s) ℂ i →ₗ[ℂ] ℂ),
    (∀ x, w (X.castB _ i ℚ ℂ x) = u x) ∧ ∀ j, w (X.period s i (d j)) = v j}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, h, g⟩ ⟨a', b', h', g'⟩
    exact ⟨a+a', b+b', fun x => by
      rw [LinearMap.add_apply, LinearMap.add_apply, h, h', Rat.cast_add], by simp [g, g']⟩
  smul_mem' := by
    rintro q _ ⟨a, b, h, g⟩
    exact ⟨q • a, q • b, fun x => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, h]
      simp [Rat.smul_def], by simp [g, Rat.smul_def]⟩

variable [Fintype I] [DecidableEq I] [HBFinite] [Frames.PeriodBC]

lemma Frames.eval_dual_period (r : X.Frames s i I)
    (w : X.HB (Sp.pt s) ℂ i →ₗ[ℂ] ℂ) :
    (fun j => w (X.period s i (r.d j))) =
      (glDual r.period).val *ᵥ (fun j => w (r.bc j)) := by
  funext j
  rw [r.period_d j, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

/-- To certify a period matrix in unspecified Betti frames, given the rank,
it suffices to check that each column is a rational period vector. -/
lemma exists_frames_dual_period
    (d : I → X.HD i)
    (rank : finrank ℂ (X.HB (Sp.pt s) ℂ i) = Fintype.card I)
    (P : GL I ℂ)
    (h : ∀ j : I, (fun l => P l j) ∈ rationalPeriods s d) :
    ∃ r : X.Frames s i I, (∀ j, r.d j = d j) ∧ glDual r.period = P := by
  change ∀ j, ∃ _ _, _ at h
  choose u w hc hw using h
  have : Frames.Existence := Frames.Existence.assemblyStep
  obtain ⟨n, ⟨r₀⟩⟩ := X.exists_frames s i
  have card : Fintype.card I = Fintype.card (Fin n) :=
    rank.symm.trans (Module.finrank_eq_card_basis r₀.bcBasis)
  have wc (c : I → ℂ) :
      LinearMap.pi w (∑ l, c l • X.period s i (d l)) = c ᵥ* P.val := by
    funext j
    simp only [LinearMap.pi_apply, map_sum, map_smul, hw, smul_eq_mul]
    rfl
  have wi : Function.Injective (LinearMap.pi w) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [rank, Module.finrank_pi])).mpr
    intro b
    exact ⟨_, (wc (b ᵥ* (P⁻¹).val)).trans (by rw [vecMul_vecMul, Units.inv_mul, vecMul_one])⟩
  have ui : Function.Injective (LinearMap.pi u) := by
    intro x y hxy
    apply X.castB_injective _ _ ℚ ℂ
    apply wi
    funext j
    rw [LinearMap.pi_apply, LinearMap.pi_apply, hc, hc]
    exact congrArg _ (congrFun hxy j)
  let e := LinearEquiv.ofBijective _ ⟨ui,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_eq_card_basis r₀.b, Module.finrank_pi, card])).mp ui⟩
  have di : Function.Injective (Fintype.linearCombination k d) := by
    intro x y hxy
    have h : (fun j => s (x j)) = fun j => s (y j) := by
      apply vecMul_injective_of_isUnit P.isUnit
      dsimp only
      rw [← wc, ← wc]
      simp_rw [← (X.period s i).map_smulₛₗ, ← map_sum]
      exact congrArg (fun z => LinearMap.pi w (X.period s i z)) hxy
    exact funext fun j => s.injective (congrFun h j)
  have := Module.Finite.of_basis r₀.d
  obtain ⟨D, hD⟩ := FormsBasis.of_bijective_linearCombination ⟨di,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_eq_card_basis r₀.d, Module.finrank_pi, card])).mp di⟩
  let r : X.Frames s i I := ⟨(Pi.basisFun ℚ I).map e.symm, D⟩
  have hd (j) : r.d j = d j := congrFun hD j
  refine ⟨r, hd, Units.ext (Matrix.ext fun l j => ?_)⟩
  have hb (a) : w j (r.bc a) = (Pi.single j 1 : I → ℂ) a := by
    rw [Frames.bc, hc]
    have e₁ : e (r.b a) = Pi.single a 1 := by simp [r]
    change ((e (r.b a) j : ℚ) : ℂ) = _
    rw [e₁]
    by_cases h : j = a <;> simp [h, eq_comm]
  have h := congrFun (r.eval_dual_period (w j)) l
  simp only [hd, hw, hb, mulVec_single_one] at h
  exact h.symm

end OAI.NumberTheory.Transcendence.Cell

namespace OAI.NumberTheory.Transcendence.Curves.Cobar

namespace Curve

open Cell Groups KaehlerDifferential

variable {k A α : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
  (x y : Sol (.id k) A) (n : ℕ)

/-- The smooth curve. -/
abbrev affSm (k A : Type) [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A] :
    SmFT k where
  toSFT := SFT.aff k A
  smooth := SmoothCurve.smooth_aff ..

abbrev sec : 𝟙_ _ ⟶ affSm k A := ⟨x.affSec⟩

abbrev raw := Raw.cell x.affSec y.affSec n
abbrev bar := (path (sec x) (sec y) n).map (SmFT.forget k)

def includeRaw : bar x y n ⟶ raw x y n := forgetToRaw (sec x) (sec y) n

def projectRaw : raw x y n ⟶ bar x y n := forgetOfRaw (sec x) (sec y) n

variable {x y n}

/-- Input criterion for classes in the raw cell. -/
def Integrates (ω : α → Ω[A⁄k]) (d : Word α n → (raw x y n).HD 0) : Prop :=
  ∀ (s : k →+* ℂ) (γ : πpath (x.extend s) (y.extend s)),
    ∃ p, Path.Homotopic.Quotient.mk p = γ ∧ ∀ w,
      Raw.eval (affPath x y p) ((raw x y n).period s 0 (d w)) = regularWord γ (w.val.map ω)

def inBar (d : Word α n → (raw x y n).HD 0) (w : Word α n) : (bar x y n).HD 0 :=
  pullD 0 (includeRaw x y n) (d w)

variable {s : k →+* ℂ}

def eval (p : Path (x.extend s) (y.extend s)) {R : Type} [Ring R] :
    (bar x y n).HB (Sp.pt s) R 0 →ₗ[R] R :=
  (Raw.eval (affPath x y p)).comp (pullB _ R 0 (projectRaw x y n))

lemma eval_cast (p : Path (x.extend s) (y.extend s))
    (v : (bar x y n).HB (Sp.pt s) ℚ 0) :
    eval p ((bar x y n).castB _ 0 ℚ ℂ v) = eval p v := by
  unfold eval pullB
  rw [LinearMap.comp_apply, castB_apply, ← postS_pullS, Raw.eval_post]
  rfl

variable [Geo.Comparison] [CurveVanish] [KunB] [Finite α]

lemma rank (x y : Sol (.id k) A) (n : ℕ) (b : PathBasis (Sol s A) α) :
    finrank ℂ ((bar x y n).HB (Sp.pt s) ℂ 0) = Fintype.card (Word α n) := by
  have h := profile_path (sec x) (sec y) (profile_pair b (x.extend s) x.affSec) n
  exact (h.le.antisymm (h.ge trivial)).trans (Nat.card_eq_fintype_card ..)

namespace Integrates

variable {ω : α → Ω[A⁄k]} {d : Word α n → (raw x y n).HD 0}
  (h : Integrates ω d)

include h

lemma eval_inBar (b : PathBasis (Sol s A) α) (γ : πpath (x.extend s) (y.extend s)) :
    ∃ p, Path.Homotopic.Quotient.mk p = γ ∧ ∀ w,
      eval p ((bar x y n).period s 0 (inBar d w)) =
        (regularHolonomy ω (.fin n) γ).coeff w := by
  obtain ⟨p, hp, he⟩ := h s γ
  refine ⟨p, hp, fun w => ?_⟩
  rw [inBar, period_pullD, regularHolonomy_coeff, ← he]
  unfold eval
  rw [LinearMap.comp_apply]
  exact congrArg _ (right_inv_forget (sec x) (sec y) n
    (profile_single b (x.extend s)) (profile_pair b (x.extend s) x.affSec) _)

variable [Frames.PeriodBC] [DecidableEq α]

lemma exists_frames (b : PathBasis (Sol s A) α)
    (P : GL (Word α n) ℂ)
    (span : ∀ j, (⟨fun w => P w j⟩ : TWords ℂ α n) ∈ Submodule.span ℚ
      (Set.range (fun γ : πpath (x.extend s) (y.extend s) => regularHolonomy ω (.fin n) γ))) :
    ∃ r : (bar x y n).Frames s 0 (Word α n),
      (∀ j, r.d j = inBar d j) ∧ glDual r.period = P := by
  apply exists_frames_dual_period _ (rank x y n b)
  have aux : Submodule.span ℚ (Set.range (fun γ : πpath (x.extend s) (y.extend s) =>
        regularHolonomy ω (.fin n) γ)) ≤
      (rationalPeriods s (inBar d)).comap (Series.coeffEquivₗ ℚ).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨γ, rfl⟩
    obtain ⟨p, _, hp⟩ := h.eval_inBar b γ
    exact ⟨eval p, eval p, eval_cast p, hp⟩
  exact fun j => aux (span j)

variable [CurveTopo] [Perfect]

attribute [local instance] analyticCurve

lemma compGL (b : PathBasis (Sol s A) α) (hω : IsFormBasis ω) :
    ∃ r : (bar x y n).Frames s 0 (Word α n),
      (∀ j, r.d j = inBar d j) ∧
      glDual r.period = b.compGL ω n (x.extend s) (y.extend s) := by
  apply h.exists_frames b
  intro j
  change _ ∈ Submodule.span ℚ (Set.range ((holonomySeries n (oneForm s ∘ ω)).app :
    πpath (x.extend s) (y.extend s) → _))
  rw [b.span_app]
  refine Submodule.subset_span ⟨j, Series.coeff_injective ?_⟩
  funext w
  rw [Series.coeff_eq, b.compGL_val hω]
  exact (Series.toMatrix_apply ..).symm

lemma matches_betti (b : PathBasis (Sol s A) α) (hω : IsFormBasis ω)
    (r : (bar x y n).Frames s 0 (Word α n))
    (rd : ∀ j, r.d j = inBar d j)
    (rP : glDual r.period = b.compGL ω n (x.extend s) (y.extend s)) :
    Raw.Matches b (projectRaw x y n) r.b := by
  intro γ
  obtain ⟨p, hp, he⟩ := h.eval_inBar b γ
  refine ⟨p, hp, fun i => ?_⟩
  have ee : (fun j => eval p (r.bc j)) = (b.betti ℂ n γ).coeff := by
    apply mulVec_injective_of_isUnit (glDual r.period).isUnit
    rw [← r.eval_dual_period, rP, b.compGL_betti hω]
    simp only [rd]
    exact funext he
  have ei := congrFun ee i
  rw [Frames.bc, eval_cast, Series.coeff_eq, ← b.map_betti (algebraMap ℚ ℂ), Series.map_apply] at ei
  exact (algebraMap ℚ ℂ).injective ei

end Integrates
end Curve

open Curve Cell KaehlerDifferential

/-- Existence of word classes. -/
class WordPeriods : Prop where
  exists_integrates {k A α : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
      (x y : Sol (.id k) A) (n : ℕ) (ω : α → Ω[A⁄k]) :
    ∃ d : Word α n → (raw x y n).HD 0, Integrates ω d

theorem assemblyStepPathRealization [WordPeriods] [Geo.Comparison] [Frames.PeriodBC] [KunB]
    [CurveTopo] [CurveVanish] [Perfect] [Raw.BarGalois] [ProGalois] :
    PathRealization where
  witness F n := by
    obtain ⟨d, h⟩ := WordPeriods.exists_integrates F.x F.y n F.ω
    obtain ⟨r, rd, rP⟩ := h.compGL F.b F.basis
    refine ⟨_, r, rP, fun p σ => ?_⟩
    rw [(h.matches_betti F.b F.basis r rd rP).etTrans]
    rfl

end OAI.NumberTheory.Transcendence.Curves.Cobar
