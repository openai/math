module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.HorizontalObjects
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.RationalGauges

/-!
# Evaluations on the line and analytic probes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open Polynomial Filter Topology AlgebraicGeometry CategoryTheory

variable {K : Type} [Field K] {D : K[X]} {σ : K →+* ℂ} {U : Set ℂ}
  {z : ℂ}

abbrev Domain (D : K[X]) (σ : K →+* ℂ) := {z | D.eval₂ σ z ≠ 0}

lemma Eval.mem {ρ} (h : Eval D σ z ρ) : z ∈ Domain D σ :=
  exists_iff.mp ⟨_,h⟩

lemma Eval.unique {ρ τ} (h : Eval D σ z ρ) (h' : Eval D σ z τ) : ρ = τ :=
  Loc.ext (RingHom.congr_fun (h.1.trans h'.1.symm)) (h.2.trans h'.2.symm)

lemma isOpen_domain (D : K[X]) (σ : K →+* ℂ) : IsOpen (Domain D σ) := by
  simp_rw [Domain, ← eval_map]
  exact isOpen_ne_fun (D.map σ).continuous continuous_const

structure LineProbe (D : K[X]) (σ : K →+* ℂ) (U : Set ℂ) where
  eval : U → Loc D →+* ℂ
  spec (z : U) : Eval D σ z (eval z)

lemma analytic_loc (σ : K →+* ℂ) (x : Loc D) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Domain D σ) ∧
      ∀ z ρ, Eval D σ z ρ → f z = ρ x := by
  obtain ⟨⟨a,b⟩, h⟩ := IsLocalization.surj (Submonoid.powers D) x
  change x * Loc.pol D b = Loc.pol D a at h
  have hu : IsUnit (Loc.pol D b) := IsLocalization.map_units _ b
  have anal (z : ℂ) (p : K[X]) : AnalyticAt ℂ (fun w => p.eval₂ σ w) z := by
    simp_rw [← eval_map]
    exact (p.map σ).differentiable.analyticAt _
  refine ⟨fun z => a.eval₂ σ z / b.val.eval₂ σ z, fun z hz => ?_, fun z ρ e => ?_⟩
  · obtain ⟨ρ,e⟩ := Eval.exists_iff.mpr hz
    exact (anal z a).div (anal z b) (by rw [← e.poly]; exact (hu.map ρ).ne_zero)
  · dsimp
    rw [← e.poly, ← e.poly, ← h, map_mul, mul_div_cancel_right₀ _ (hu.map ρ).ne_zero]

namespace LineProbe

variable (p : LineProbe D σ U)

lemma exists_sub (h : U ⊆ Domain D σ) : Nonempty (LineProbe D σ U) := by
  choose ev he using fun z : U => Eval.exists_iff.mpr (h z.property)
  exact ⟨ev, he⟩

include p in
lemma sub : U ⊆ Domain D σ := fun z hz => (p.spec ⟨z, hz⟩).mem

lemma continuous_eval (x : Loc D) : Continuous (fun z => p.eval z x) := by
  obtain ⟨f, h, hf⟩ := analytic_loc σ x
  exact ((h.continuousOn.mono p.sub).domRestrict).congr (fun z => hf z _ (p.spec z))

def probe : C(U, (Sp (Loc D)).pt ℂ) :=
  ⟨fun z => Sp.pt (p.eval z), Sp.continuous_pt p.continuous_eval⟩

lemma small (hz : z ∈ Domain D σ) :
    ∃ r : ℝ, 0 < r ∧ Nonempty (LineProbe D σ (Metric.ball z r)) := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp (isOpen_domain D σ) z hz
  exact ⟨r, hr, exists_sub h⟩

end LineProbe

namespace Family

variable {d : ℕ} (F : Family qbar d) (τ : qbar →+* ℂ)

lemma small_probe (z) (hz : z ∈ Domain F.D τ) :
    ∃ r : ℝ, 0 < r ∧ Nonempty (F.Probe τ (Metric.ball z r)) := by
  obtain ⟨r, hr, ⟨p⟩⟩ := LineProbe.small hz
  exact ⟨r, hr, ⟨p.eval, p.spec, p.probe, fun _ => rfl⟩⟩

variable {F τ}

abbrev Probe.line (p : F.Probe τ U) : LineProbe F.D τ U :=
  ⟨p.eval,p.eval_spec⟩

lemma Probe.line_probe (p : F.Probe τ U) : p.line.probe = p.probe :=
  ContinuousMap.ext fun z => (p.probe_spec z).symm

lemma base_iff (x : (Sp F.R).pt ℂ) :
    F.ground.pt x = Sp.pt τ ↔
      Eval F.D τ (x.toRingHom F.u) x.toRingHom := by
  rw [ground, Sp.map_pt,
    (Function.LeftInverse.injective Sp.toRingHom_pt).eq_iff, Eval]
  exact (and_iff_left rfl).symm

lemma base_homeo (F : Family qbar d) (τ : qbar →+* ℂ) :
    ∃ e : F.BasePoints τ ≃ₜ Domain F.D τ, ∀ x, (e x).val = F.parameter τ x := by
  obtain ⟨p⟩ : Nonempty (LineProbe F.D τ (Domain F.D τ)) :=
    LineProbe.exists_sub subset_rfl
  have h (z) : F.ground.pt (Sp.pt (p.eval z)) = Sp.pt τ := by
    rw [ground, Sp.map_pt, Sp.toRingHom_pt, (p.spec z).1]
  let e : F.BasePoints τ ≃ₜ Domain F.D τ :=
    { toFun := fun x => ⟨F.parameter τ x, ((base_iff x.val).mp x.property).mem⟩
      invFun := fun z => ⟨Sp.pt (p.eval z), h z⟩
      left_inv := fun x => Subtype.ext <|
        (congrArg Sp.pt ((p.spec _).unique ((base_iff x.val).mp x.property))).trans
          (Sp.pt_toRingHom _)
      right_inv := fun z => Subtype.ext (by
        change (Sp.pt (p.eval z)).toRingHom F.u = z.val
        rw [Sp.toRingHom_pt]
        exact (p.spec z).2)
      continuous_toFun := ((Sp.continuous_toRingHom_apply _ _).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := p.probe.continuous.subtype_mk _ }
  exact ⟨e, fun _ => rfl⟩

lemma point_iff (p : F.Probe τ U) (x : F.space.X.pt ℂ) (z : U) :
    F.space.π.pt x = p.probe z ↔
      (F.space.π ≫ F.ground).pt x = Sp.pt τ ∧
      (F.space.π.pt x).toRingHom F.u = z := by
  rw [p.probe_spec, Scheme.pt.pt_comp, base_iff]
  constructor
  · intro e
    rw [e, Sp.toRingHom_pt,
      show p.eval z F.u = z from (p.eval_spec z).2]
    exact ⟨p.eval_spec z, rfl⟩
  · rintro ⟨h, e⟩
    rw [e] at h
    rw [← h.unique (p.eval_spec z), Sp.pt_toRingHom]

lemma probePicture (F : Family qbar d) (τ : qbar →+* ℂ) :
    F.ProbePicture τ := by
  obtain ⟨b,hb⟩ := F.base_homeo τ
  have hc : Continuous (F.parameterOf τ) :=
    (Sp.continuous_toRingHom_apply _ F.u).comp
      (F.space.π.continuous_pt.comp continuous_subtype_val)
  refine ⟨?_, ?_, hc, fun U p => ?_⟩
  · rw [← show Subtype.val ∘ b = _ from funext hb, b.surjective.range_comp,
      Subtype.range_coe]
  · rw [← show Subtype.val ∘ b = _ from funext hb]
    exact (isOpen_domain _ _).isOpenEmbedding_subtypeVal.comp b.isOpenEmbedding
  change ∃ e : {y : F.space.X.pt ℂ × U // F.space.π.pt y.1 = p.probe y.2} ≃ₜ _, _

  let T := {y : F.space.X.pt ℂ × U // F.space.π.pt y.1 = p.probe y.2}
  have h (y : T) := (point_iff ..).mp y.property
  let f (y : T) : F.ComplexPoints τ := ⟨y.val.1, (h y).1⟩
  have hf (y : T) : F.parameterOf τ (f y) = y.val.2.val := (h y).2
  let e : T ≃ₜ {x : F.ComplexPoints τ // F.parameterOf τ x ∈ U} :=
    { toFun := fun y => ⟨f y, (hf y).symm ▸ y.val.2.property⟩
      invFun := fun x => ⟨(x.val.val, ⟨_, x.property⟩),
        (point_iff ..).mpr ⟨x.val.property,rfl⟩⟩
      left_inv := fun y => Subtype.ext (Prod.ext rfl (Subtype.ext (hf y)))
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.fst.subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).prodMk
        ((hc.comp continuous_subtype_val).subtype_mk _)).subtype_mk _ }
  exact ⟨e, fun y => ⟨rfl,hf y⟩⟩

end Family

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
