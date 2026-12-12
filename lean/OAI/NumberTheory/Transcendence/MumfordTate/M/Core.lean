module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Probe
public import OAI.NumberTheory.Transcendence.MumfordTate.M.CuspSeries
public import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix

/-!
# Core of a complete probe
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Probe

open Matrix Curves
open Groups

variable {B : L.Base} {U F T : Type}
  [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
  [Fintype T] [DecidableEq T]

variable (P : Probe B U F T)

lemma span_map_pi_top {m i R S : Type*} [Finite m] [CommRing R] [CommRing S]
    (φ : R →+* S) (v : i → m → R)
    (h : Submodule.span R (Set.range v) = ⊤) :
    Submodule.span S (Set.range (fun x => φ ∘ v x)) = ⊤ := by
  classical
  let f : (m → R) →ₛₗ[φ] (m → S) :=
    { toFun := fun z => φ ∘ z
      map_add' := fun _ _ => funext fun _ => map_add φ _ _
      map_smul' := fun _ _ => funext fun _ => map_mul φ _ _ }
  let W := Submodule.span S (Set.range (fun x => φ ∘ v x))
  have hW : ⊤ ≤ W.comap f := by
    rw [← h, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    change φ ∘ v x ∈ W
    exact Submodule.subset_span ⟨x, rfl⟩
  apply top_unique
  rw [← (Pi.basisFun S m).span_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  have ha : Pi.basisFun S m a = f (Pi.single a 1) := by
    rw [Pi.basisFun_apply]
    change Pi.single a 1 = φ ∘ Pi.single a 1
    funext b
    by_cases e : b = a <;> simp [e]
  rw [ha]
  exact hW (Submodule.mem_top (x := Pi.single a 1))

lemma monQ_map (γ : B.Loop) :
    (P.monQ γ).val.map (algebraMap ℚ ℂ) = (P.monC γ).val :=
  Matrix.ext fun _ _ => (IsScalarTower.algebraMap_apply ℤ ℚ ℂ _).symm

lemma Valid.goodC {P : Probe B U F T} (h : P.Valid) (γ : B.Loop) :
    IsGood (P.monC γ).val P.bC.val P.bC.val 1 1 := by
  have h' := (h.good γ).map (algebraMap ℚ ℂ)
  rw [P.monQ_map, map_one, Matrix.map_one _ (map_zero (algebraMap ℚ ℂ)) (map_one _)] at h'
  exact h'

variable (h : P.Valid) (s : ℂ)

lemma reader_ne : ∃ i : F, (P.flat h s).R (.inl i) ≠ 0 :=
  Function.ne_iff.mp h.ne

lemma readC_eq (γ : B.Loop) :
    (P.flat h s).readC γ = readVec ((P.monC γ).val *ᵥ P.ηC) := by
  change (algebraMap ℤ ℂ) ∘ (readVec P.η ᵥ* (h.flag γ).extGL⁻¹.val) = _
  rw [(h.flag γ).reader]
  exact funext fun i => RingHom.map_mulVec _ _ _ _

lemma readC_eq_cast (γ : B.Loop) :
    (P.flat h s).readC γ =
      (algebraMap ℚ ℂ) ∘ readVec ((P.monQ γ).val *ᵥ P.ηQ) := by
  rw [readC_eq, ← P.monQ_map,
      show P.ηC = (algebraMap ℚ ℂ) ∘ P.ηQ from
        funext fun _ => IsScalarTower.algebraMap_apply ℤ ℚ ℂ _]
  exact funext fun _ => (RingHom.map_mulVec _ _ _ _).symm

lemma reader_span :
    Submodule.span ℂ (Set.range (P.flat h s).readC) = ⊤ := by
  rw [funext (P.readC_eq_cast h s)]
  exact span_map_pi_top _ _ h.span

lemma writeCol_eq (γ : B.Loop) :
    (P.flat h s).writeCol γ = s • (P.bC.val *ᵥ ((P.flat h s).readC γ ∘ Sum.inl)) := by
  rw [readC_eq]
  change (h.goodC γ).flag.extGL.val.toBlocks₁₁ *ᵥ (s • (P.bC.val *ᵥ fpart P.ηC)) =
    s • (P.bC.val *ᵥ fpart ((P.monC γ).val *ᵥ P.ηC))
  rw [mulVec_smul, ← (h.goodC γ).writer, one_smul]

lemma writer_span (hs : s ≠ 0) :
    Submodule.span ℂ (Set.range (P.flat h s).writeCol) = ⊤ := by
  let pr : (F ⊕ T → ℂ) →ₗ[ℂ] (F → ℂ) :=
    { toFun := fun x => x ∘ Sum.inl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let f := s • (glLinear P.bC).toLinearMap.comp pr
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := (glLinear P.bC).surjective (s⁻¹ • y)
    refine ⟨Sum.elim x 0, ?_⟩
    change s • glLinear P.bC x = y
    rw [hx, smul_inv_smul₀ hs]
  have hw : (P.flat h s).writeCol = f ∘ (P.flat h s).readC :=
    funext (writeCol_eq P h s)
  rw [hw, Set.range_comp, ← Submodule.map_span, reader_span, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hsurj

variable {P s}

namespace Complete

variable {A : Periods B (U ⊕ F ⊕ T)} {η : U ⊕ F ⊕ T → PowerSeries ℚ}

/-- The core from complete probe data. -/
def core (H : P.Complete A s η) : L.Core T F where
  toFlatData := P.flat H.valid s
  reader_ne := P.reader_ne H.valid s
  reader_span := P.reader_span H.valid s
  writer_span := P.writer_span H.valid s H.s_ne
  P := glDual H.dualP
  A γ := (H.good γ).flag.extGL
  A_mon p _ γ := by
    calc
      _ = ((H.good γ).flag.gl_mul (H.valid.goodC p).flag).extGL :=
        IsFlag.extGL_congr _ _ (H.isPeriod.mon p γ)
      _ = _ := (H.good γ).flag.extGL_mul (H.valid.goodC p).flag
  A₂₁ γ := (H.good γ).flag.extGL₂₁
  A₂₂ γ := (H.good γ).extGL₂₂
  A_analytic γ i j :=
    analyticAt_GL_inv (A.near γ) (H.isPeriod.analytic γ) (.inr j) (.inr i)
  rd := readVec η
  wd := (H.pairPoly.map Polynomial.coeToPowerSeries.ringHom) *ᵥ fpart η
  rd_denom i := H.isCusp.denom _
  wd_denom i := L.PSDenom.sum fun _ _ =>
    (L.PSDenom.polynomial _).mul (H.isCusp.denom _)
  matches_cusp := by
    obtain ⟨δ, pos, hs⟩ := H.isCusp.sums
    refine ⟨δ, pos, ?_⟩
    intro x hx p hp
    have he : ∀ i, HasCuspSum (x : ℂ) (η i) (((A (.mk p)).val *ᵥ P.ηC) i) :=
      hs x hx p hp
    constructor
    · intro i
      change HasCuspSum (x : ℂ) (readVec η i)
        ((readVec P.ηC ᵥ* (H.good (.mk p)).flag.extGL⁻¹.val) i)
      rw [(H.good (.mk p)).flag.reader]
      exact he _
    · intro i
      change HasCuspSum (x : ℂ)
        (((H.pairPoly.map Polynomial.coeToPowerSeries.ringHom) *ᵥ fpart η) i)
        (((H.good (.mk p)).flag.extGL.val.toBlocks₁₁ *ᵥ
          (s • (P.bC.val *ᵥ fpart P.ηC))) i)
      rw [(H.good (.mk p)).writer]
      exact HasCuspSum.sum fun j _ => (he _).polynomial_mul (H.pairPoly i j)

variable (H : P.Complete A s η)

theorem core_flat : H.core.toFlatData = P.flat H.valid s := rfl
theorem core_M (γ : B.Loop) : H.core.M γ = (H.valid.flag γ).extGL := rfl
theorem core_R : H.core.R = readVec P.η := rfl
theorem core_W : H.core.W = s • (P.bC.val *ᵥ fpart P.ηC) := rfl
theorem core_P : H.core.P = glDual H.dualP := rfl

theorem core_A {x : B.plane} (γ : πpath B.anchor x) :
    H.core.A γ = (H.good γ).flag.extGL := rfl

theorem core_rd : H.core.rd = readVec η := rfl

theorem core_wd :
    H.core.wd = (H.pairPoly.map Polynomial.coeToPowerSeries.ringHom) *ᵥ fpart η := rfl

end Complete
end OAI.NumberTheory.Transcendence.MumfordTate.M.Probe
