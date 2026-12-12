module

public import OAI.NumberTheory.Transcendence.Eff.GaloisSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.PackageInput
import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoRec
import OAI.NumberTheory.Transcendence.Eff.Matrix
import OAI.NumberTheory.Transcendence.Eff.Nonuniform
import OAI.NumberTheory.Transcendence.Eff.Galois
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import OAI.NumberTheory.Transcendence.Groups.MatrixFieldMore
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Etale

/-! # Applying the adelic algorithm to expressions

Given a realization-class satisfying the inputs, we show that the adelic
period-input algorithm gives the adelic theorem. This involves passing
to the specified frame, checking invariance under change of de Rham
coordinates, and availability for all systems in the class. For effective
completion of inputs we follow `One/E/Expression`.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix Effective

variable {K : IntermediateField ℚ ℂ}
  {n : Type} [DecidableEq n] [Fintype n]

variable {X Y : Sys K n}

lemma answer_eq [NumberField K] [ERep n] (h : X.IsHom Y 1) :
    answer X = answer Y := by
  have ht : X.T = Y.T := funext fun i => Units.ext (by simpa using h.comm i)
  have hc : X.componentField = Y.componentField := by
    have hr : IsRationalPoint K (Y.P * X.P⁻¹) := by
      rw [isRationalPoint_gl_iff]
      simpa only [RSys.dR, mul_one, Units.val_mul] using h.rat_dR
    unfold RSys.componentField
    rw [hr.matrixField_eq]
  have hρ : X.rhoAdic = Y.rhoAdic := by
    unfold RSys.rhoAdic RSys.rho
    rw [ht]
  have hm : X.mt RI.hod = Y.mt RI.hod := by
    exact le_antisymm
      (X.mt_minimal _ (Y.zClosed_mt _) (Y.definedOver_mt _) (ht ▸ Y.T_mem_mt _))
      (Y.mt_minimal _ (X.zClosed_mt _) (X.definedOver_mt _) (ht ▸ X.T_mem_mt _))
  unfold answer componentsTask Representatives.data Stable CorrectFor
  simp only [RSys.base_rhoAdic]
  rw [hm, ht, hρ]
  generalize_proofs hleX hleY
  revert hleX hleY
  rw [hc]
  intros
  rfl

lemma framed_mono (X : Sys K n) (s : GL n ℚ) :
    GeoExpr.Mono (framed X s) X s.val := by
  let L := GeneralLinearGroup.map (n := n) (algebraMap ℚ ℂ)
  have h : X.IsHom (framed X s) (L s⁻¹).val :=
    RSys.isHom_changeFrames
      (isRationalPoint_gl_iff_range.mpr ⟨_, rfl⟩)
      (by simp)
  refine ⟨?_, minj_gl (L s)⟩
  change (framed X s).IsHom X (L s).val
  simpa only [map_inv, inv_inv] using h.inv

variable {geo : GeoPred} {seed : SysData}

lemma FromPeriod.algorithm (h : FromPeriod geo)
    (a : GeoAlgorithm geo seed) (b : GeoByPeriod geo seed) :
    Algorithm seed := by
  eff_intro K _ i e _ inp s X hX
  let e' := e.sub (j := i) s.val
  have h' : e'.Fits (framed X s) :=
    GeoExpr.Fits.eq_6 .. ▸ ⟨X, hX, framed_mono X s⟩
  eff_have : finData i
  · eff_apply GeoExpr.can_index_tag K seed i e eff_fst; eff
  eff_have : e'.input seed
  · unfold e'
    rw [GeoExpr.input, GeoExpr.tag]
    eff_split
    · eff_change finData i; eff
    · eff
  eff_obtain Y hY (fr) := (a.completion) K i e' eff_snd ⟨_, h'⟩
  · eff
  · eff
  eff_have pd : sysPeriodData geo K Y
  · eff_apply (b.of_made) K i Y
    · eff
    · eff
    · eff_use e'
      eff_split
      · eff
      eff_split
      · eff
      · exact hY
  rw [answer_eq (a.unique e' h' hY)]
  eff_apply h K i Y
  all_goals eff

lemma framed_one (X : Sys K n) : framed X 1 = X := by
  unfold framed
  apply RSys.ext <;> simp [RSys.changeFrames]

lemma framed_T (X : Sys K n) (s : GL n ℚ) (i) :
    (framed X s).T i =
      (GeneralLinearGroup.map (algebraMap ℚ ℂ) s)⁻¹ * X.T i *
        GeneralLinearGroup.map (algebraMap ℚ ℂ) s := by
  simp [framed]

lemma framed_rhoAdic (hx : X.Etale) (s : GL n ℚ) (p σ) :
    (framed X s).rhoAdic p σ =
      (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) s)⁻¹ * X.rhoAdic p σ *
        GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) s := by
  rw [framed, hx.changeFrames_rhoAdic, map_inv, inv_inv]

variable [NumberField K]

lemma StableOverBase.stable (h : StableOverBase X) : Stable X :=
  fun p _ => h p _

omit [NumberField K] in
lemma exists_stable (hx : Integralizable (E.et X).T) :
    ∃ s, StableOverBase (framed X s) := by
  obtain ⟨ρ, s, -, hρ⟩ := hx
  refine ⟨s, fun p σ => ⟨localRep ρ p σ, Eq.symm ?_⟩⟩
  apply RSys.rhoAdic_eq_of_map
  change realize ρ p σ = _
  simp [framed, E.et_T] at hρ ⊢
  simp [hρ, mul_assoc]

lemma framed_geo (h : GeoClosed geo) (hx : geo K X) (s : GL n ℚ) :
    geo K (framed X s) :=
  (h.tens K).subquotient hx (.of_mono (framed_mono X s).1 (framed_mono X s).2)

lemma FromPeriod.correct [EnumQbar] (h : FromPeriod geo)
    (d : PackageInput geo seed) (hx : geo K X) (hs : Stable X) :
    ∃ r, CorrectFor X r := by
  obtain ⟨rep, hf⟩ := exists_rep_finData n
  have hn := can_nfData K
  have hin := (d.algorithm.coverage _ _ X hf).mpr hx
  have hp : Can (sysPeriodData geo K X) := by
    eff_apply (d.byPeriod.of_made) K n X
    all_goals eff
  have ha : Can (answer X) := by
    eff_apply h K n X
    all_goals eff
  obtain ⟨r, hr, -⟩ := can_eFind_iff.mp (ha.right.spec hs)
  exact ⟨r, hr⟩

theorem FromPeriod.package [EnumQbar] (h : FromPeriod geo)
    (d : PackageInput geo seed) : Package geo seed where
  period := h
  algorithm := h.algorithm d.algorithm d.byPeriod
  result := by
    intro _ _ _ _ _ X hx
    constructor
    · obtain ⟨s, hs⟩ := exists_stable (d.etOrbit.integralizable (E.etGeo_et hx))
      exact ⟨s, hs, hs.stable⟩
    · intro s
      exact h.correct d (framed_geo d.closed hx s)

end OAI.NumberTheory.Transcendence.MumfordTate.J
