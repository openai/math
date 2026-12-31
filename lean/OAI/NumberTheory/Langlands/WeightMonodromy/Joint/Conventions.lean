module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.AwayAPI
public import OAI.NumberTheory.Langlands.PlacesFrobenius
import OAI.NumberTheory.Langlands.FinPlace.FrobProjection
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram
import OAI.NumberTheory.Langlands.FRep.TateRamification

/-!
# Conventions for joint normalization and symmetric moments
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

variable {F : Type} [Field F] [NumberField F]
  {L : Type} [Field L] [NumberField L] [Algebra F L] [IsGalois F L]

variable (F L) in
/-- For `Dyadic`: the image of the chosen Frobenius is an ordinary
arithmetic Frobenius, i.e. a power map modulo an ideal upstairs. -/
theorem finite_quotient :
    ∃ f : AbsGal F →* Gal(L/F), Function.Surjective f ∧ IsOpen (f.ker : Set (AbsGal F)) ∧
      ∀ v : FinPlace F, v.Unram L → ∀ w : FinPlace L, w.restrict (algebraMap F L) = v →
        IsConj (f v.aFrob) (w.arFrob F) := by
  let i : L →ₐ[F] AlgClosure F := IsAlgClosed.lift
  let := i.toAlgebra
  have : IsScalarTower F L (AlgClosure F) :=
    IsScalarTower.of_algebraMap_eq (fun x => (i.commutes x).symm)
  let f : AbsGal F →* Gal(L/F) := AlgEquiv.restrictNormalHom L
  have hi σ x : i (f σ x) = σ (i x) := σ.restrictNormal_commutes L x
  refine ⟨f, AlgEquiv.restrictNormalHom_surjective _, ?_, ?_⟩
  · refine f.ker.isOpen_of_mem_nhds (g := 1) ?_
    have : FiniteDimensional F i.fieldRange := (AlgEquiv.ofInjectiveField i).toLinearEquiv.finiteDimensional
    filter_upwards [i.fieldRange.fixingSubgroup_isOpen.mem_nhds
      i.fieldRange.fixingSubgroup.one_mem] with σ hσ
    change f σ = 1
    ext x
    exact i.injective ((hi σ x).trans (hσ ⟨i x, x, rfl⟩))
  intro v hv u hu
  let j := v.loc.bar.comp i.toRingHom
  obtain ⟨w, hw⟩ := FinPlace.exists_induces v.loc.base v.toPlace.denseRange j (fun x =>
    (congrArg v.loc.bar (i.commutes x)).trans (v.loc.commutes x))
  have he : w.restrict (algebraMap F L) = v :=
    Place.finite.inj (Place.ext fun x =>
      (hw.norm_base x).symm.trans (v.toPlace.norm_algebraMap x))
  have eq : f v.aFrob = w.arFrob F := by
    ext x
    apply j.injective
    rw [← hw.aFrob_apply ((FinPlace.unram_iff he).mp hv)]
    change v.loc.bar (i _) = _
    rw [hi, FinPlace.aFrob, v.loc.bar_galMap]
    rfl
  rw [eq]
  exact FinPlace.isConj_arFrob (he.trans hu.symm)

variable {p : ℕ} [Fact p.Prime]

theorem change_lift (v : FinPlace F) (f : ClosureHom F v.Comp)
    (hf : v.loc.base = f.base)
    (g : AbsGal v.Comp) (hg : AbsGal.degree v.Comp g = .ofAdd 1) :
    ∃ σ : AbsGal F, ∀ D : FRep (QpBar p) (AbsGal F), D.UnramifiedAt v →
      D.ρ (f.galMap g) = D.ρ (σ * v.aFrob * σ⁻¹) := by
  obtain ⟨σ, rfl⟩ := v.loc.exists_auto f hf
  have he : g * (AbsGal.aFrob v.Comp)⁻¹ ∈ AbsGal.inertia v.Comp := by
    rw [AbsGal.mem_inertia, map_mul, map_inv, AbsGal.degree_aFrob, hg, mul_inv_cancel]
  refine ⟨σ⁻¹, fun D h => ?_⟩
  rw [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply, inv_inv]
  have : (D.loc v).ρ g = (D.loc v).ρ (AbsGal.aFrob v.Comp) := by
    simpa [← map_mul] using
      congrArg (· * (D.loc v).ρ (AbsGal.aFrob v.Comp)) (h _ he)
  simp only [map_mul]
  rw [show D.ρ (v.loc.galMap g) = D.ρ v.aFrob from this]

section
variable {Γ : Type} [Group Γ] {I : Type} {Y : I → FRep ℂ Γ} {w : I → ℤ} {d : I}
    {K : Subgroup (G1 Y d)} {k : K} {q : ℝ}

theorem Represents.of_conj (hc : Centered Y w d) {a b : Γ}
    (e : IsConj (rep Y a) (rep Y b)) : Represents w q a k → Represents w q b k := by
  rintro ⟨g,hg,hk⟩
  obtain ⟨c, h⟩ := isConj_iff.mp e
  obtain ⟨z,t,rfl⟩ := hc.factors c
  rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (rep Y a),
      ← mul_assoc t.val] at h
  have he : Commute (hc.cochar z) (t.val * (rep Y a * t.val⁻¹)) :=
    Subtype.ext (lam_commute _ _ _ _)
  rw [← mul_assoc, he.eq, mul_inv_cancel_right, ← mul_assoc] at h
  refine ⟨t * g * t⁻¹, fun i => ?_, (isConj_iff.mpr ⟨t,rfl⟩).symm.trans hk⟩
  change (block Y i).ρ (t.val * g.val * t.val⁻¹) =
    _ • (block Y i).ρ (rep Y b)
  rw [map_mul, map_mul, hg, mul_smul_comm, smul_mul_assoc, ← h, map_mul, map_mul]
  rfl

end

variable (v : FinPlace F) (f : ClosureHom F v.Comp) (hf : v.loc.base = f.base)
  (g : AbsGal v.Comp) (hg : AbsGal.degree v.Comp g = .ofAdd 1)

include hf hg

/-- Trace is independent of the choice of Frobenius. -/
theorem trace_change_lift (D : FRep (QpBar p) (AbsGal F)) (hv : D.Good v) :
    D.char (f.galMap g) = D.aFrobTrace v := by
  obtain ⟨σ,hσ⟩ := change_lift (p := p) v f hf g hg
  exact (congrArg (LinearMap.trace _ _) (hσ _ hv.2)).trans (D.char_conj ..)

/-- The conjugacy class in `JointNormalization` is independent of the choice of Frobenius. -/
theorem represents_change_lift [PeriodRings] {I : Type} {ι : QpBar p ≃+* ℂ}
    {X : I → FRep (QpBar p) (AbsGal F)} (hv : v ∈ commonGood X)
    (hc : Centered (compared ι X) (weights X) none)
    {K : Subgroup (G1 (compared ι X) none)} (k : K) :
    Represents (weights X) v.q v.aFrob k ↔ Represents (weights X) v.q (f.galMap g) k := by
  suffices e : IsConj (rep (compared ι X) v.aFrob) (rep (compared ι X) (f.galMap g)) from
    ⟨Represents.of_conj hc e, Represents.of_conj hc e.symm⟩
  obtain ⟨σ,hσ⟩ := change_lift (p := p) v f hf g hg
  have hu : ∀ i, (withTate X i).UnramifiedAt v
    | none => ((FRep.good_tateLine_iff 1).mpr hv.1).2
    | some i => hv.2 i
  refine isConj_iff.mpr ⟨rep (compared ι X) σ, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]
  let := ι.toRingHom.toAlgebra
  exact Subtype.ext (funext fun i => Units.ext
    (congrArg (LinearMap.baseChange ℂ) (hσ _ (hu i)).symm))

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

open MeasureTheory.Langlands

open _root_.MeasureTheory PNT

theorem interval_integrable (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun y => Complex.exp (Complex.I * t * Real.log y)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro y hy
  have : y ≠ 0 := (ha.trans_le hy.1).ne'
  apply ContinuousAt.continuousWithinAt
  fun_prop

theorem haar_integrable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] :
    (haarProb K).IsHaarMeasure ∧ IsProbabilityMeasure (haarProb K) ∧
    ∀ P : K → ℂ, Continuous P → Integrable P (haarProb K) :=
  ⟨inferInstance, inferInstance, fun _ h =>
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {D : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}

theorem good_sym {v : FinPlace F} (h : D.Good v) (n : ℕ) : (D.sym n).Good v := by
  refine ⟨h.1, fun g hg => ?_⟩
  change ((D.loc v).sym n).ρ g = 1
  rw [FRep.ρ_sym, h.2 g hg]
  exact SymmetricPower.map_id

open Filter

variable (F L) in
theorem cofinite_unram : {v : FinPlace F | v.Unram L} ∈ cofinite :=
  FinPlace.almost_every_unram (algebraMap F L)

/-- Reading `Dyadic` with a finite Galois extension. -/
theorem Dyadic.arFrob {s : Set (FinPlace F)} (h : Dyadic ι D s)
    [IsGalois F L] (hs : ∀ v ∈ s, v.Unram L)
    (w : FinPlace F → FinPlace L) (hw : ∀ v, (w v).restrict (algebraMap F L) = v)
    (c : Gal(L/F) → ℂ) (hc : ∀ a b, IsConj a b → c a = c b) (n : ℕ) :
    let u := s.indicator fun v => c ((w v).arFrob F) * U n (x ι D v)
    ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → ∀ t : ℝ,
      ‖(∑ v ∈ ((ideals F).through (2*X)).filter (fun v => X < v.q),
          Real.log v.q • (u v * Complex.exp (Complex.I * t * Real.log v.q)))
        - (if n = 0 then (∑ g, c g) / Fintype.card Gal(L/F) else 0) *
          (∫ y in X..2*X, Complex.exp (Complex.I * t * Real.log y))‖ ≤ C * Frequency.envelope A t X := by
  obtain ⟨f,hf,hk,ha⟩ := finite_quotient F L
  intro u
  have : u = s.indicator (fun v => c (f v.aFrob) * U n (x ι D v)) := by
    funext v
    unfold u
    by_cases hv : v ∈ s
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, hc _ _ (ha _ (hs _ hv) _ (hw v))]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv]
  rw [this]
  exact h f hf hk c hc n

open Finset

/-- For reading `Dyadic.arFrob` as estimate on a single fibre upstairs,
with the tests downstairs. Take `h` a singleton indicator. -/
theorem single_fibre [IsGalois F L] (h : Gal(L/F) → ℂ) :
    ∃ c : Gal(L/F) → ℂ, (∀ a b, IsConj a b → c a = c b) ∧
      (∑ g, c g) / Fintype.card Gal(L/F) = (∑ g, h g) ∧
      ∀ v : FinPlace F, v.Unram L → ∀ u : FinPlace L, u.restrict (algebraMap F L) = v →
        Real.log v.q • c (u.arFrob F) =
          ∑ w ∈ v.over (algebraMap F L), Real.log w.q • h (w.arFrob F) := by
  classical
  refine ⟨fun g => ∑ σ, h (σ * g * σ⁻¹), ?_, ?_, ?_⟩
  · intro a b e
    obtain ⟨τ, rfl⟩ := isConj_iff.mp e
    simpa [mul_assoc] using
      (Equiv.sum_comp (Equiv.mulRight τ) (fun σ => h (σ * a * σ⁻¹))).symm
  · have s σ : ∑ g, h (σ * g * σ⁻¹) = ∑ g, h g := (MulAut.conj σ).toEquiv.sum_comp _
    rw [sum_comm]
    simp [s]
  · intro v hv u hu
    have hm : ∀ σ : Gal(L/F), σ ∈ univ → σ • u ∈ v.over (algebraMap F L) := by
      simp [FinPlace.restrict_smul, hu]
    simp_rw [← FinPlace.arFrob_smul (hv u hu)]
    rw [← sum_fiberwise_of_maps_to' hm (fun w => h (w.arFrob F)), smul_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [FinPlace.mem_over] at hw
    obtain ⟨τ, e⟩ := FinPlace.exists_smul_eq (hw.trans hu.symm)
    let f : {σ : Gal(L/F) // σ • u = w} ≃ w.decomp F :=
      (Equiv.mulRight τ).subtypeEquiv fun σ => by
        simp [FinPlace.mem_decomp, mul_smul, e]
    rw [sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr f,
      FinPlace.card_decomp, hv w hw, one_mul, ← FinPlace.q_pow_inertiaDeg hw, Nat.cast_pow,
      Real.log_pow, mul_smul, Nat.cast_smul_eq_nsmul, smul_comm]

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
