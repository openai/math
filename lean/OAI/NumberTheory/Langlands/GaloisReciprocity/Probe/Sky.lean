module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.AngleCuts
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Dial
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Variance
public import OAI.NumberTheory.Langlands.GeomAPI
public import OAI.NumberTheory.Langlands.FRep.WeightsInd

import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FRep.Geo

/-!
# Propagation of angles

Over a field containing a split imaginary quadratic E. Variance after
inducing calibrated tests down to E. Applies to any weak match; note no
assumption of local compatibility yet.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open GlobalLanglandsGroup
open scoped Classical

private lemma joint_number {k F E A : Type}
    [Field k] [Field F] [Field E] [Field A] [NumberField k]
    [Algebra k F] [Algebra k E] [Algebra k A] [FiniteDimensional k F] [FiniteDimensional k E]
    (s : F →ₐ[k] A) (t : E →ₐ[k] A) :
    NumberField ↥(s.fieldRange ⊔ t.fieldRange) := by
  have : FiniteDimensional k s.fieldRange := s.toLinearMap.finiteDimensional_range
  have : FiniteDimensional k t.fieldRange := t.toLinearMap.finiteDimensional_range
  have := IntermediateField.finiteDimensional_sup s.fieldRange t.fieldRange
  exact NumberField.of_module_finite k _

variable [PeriodRings]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F]
    {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    {w : ℤ}

private def lab (w a : ℤ) : ℤ × ℂ := (w+2*a, -(w:ℂ)/2)

variable {K}
  {e : ClosureHom ℚ F} {e' : ClosureHom ℚ E} {ι : QpBar ℓ ≃+* ℂ}
  {X Y : FRep (QpBar ℓ) (AbsGal F)} {P Q : Param (ZF K e)}

private def view (ι : QpBar ℓ ≃+* ℂ) (P : Param (ZF K e)) (σ : F →+* QpBar ℓ) :=
  P.archWeights (ι.toRingHom.comp σ)

private def predicted (w : ℤ) (X : FRep (QpBar ℓ) (AbsGal F)) (σ : F →+* QpBar ℓ) :=
  (X.ht σ).map (lab w)

private abbrev fiber (a : MotionArc K e' e) (τ : E →+* QpBar ℓ) :=
  {σ : F →+* QpBar ℓ // σ.comp a.f.base = τ}

omit [PeriodRings] in
private lemma view_ind [ArchAPI K] (a : MotionArc K e' e) (τ : E →+* QpBar ℓ) :
    ∑ σ : fiber a τ, view ι P σ = view ι (P.ind a.map) τ := by
  simp only [view, Param.archWeights_ind]
  refine Finset.sum_bij
    (fun σ _ => ⟨ι.toRingHom.comp σ, congrArg ι.toRingHom.comp σ.property⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext
      ((RingHom.cancel_left ι.toRingHom.injective).mp (congr_arg Subtype.val h)))
    ?_ (fun _ _ => rfl)
  intro v _
  have h : (ι.symm.toRingHom.comp v.val).comp a.f.base = τ := by
    rw [RingHom.comp_assoc, v.property]
    ext; simp
  refine ⟨⟨_, h⟩, Finset.mem_univ _, Subtype.ext ?_⟩
  ext; simp

private lemma predicted_tensor [GeoAPI]
    (hx : X.Geometric) (hy : Y.Geometric) (σ : F →+* QpBar ℓ) :
    Slot.diff (predicted w X σ) (predicted w Y σ) =
      predicted 0 (X.tensor Y.dual) σ := by
  simp only [predicted, Slot.diff, hx.ht_tensor hy.dual, hy.ht_dual,
    Multiset.bind_map, Multiset.map_bind, Multiset.map_map]
  congr 1
  funext a
  congr 1
  funext b
  simp [lab]
  ring


private lemma profile_split [GeoAPI] [SatakeAPI K] [ArchAPI K]
    [IndGeomAPI] [IndFrobAPI] [SplitAngles K]
    (a : MotionArc K e' e) (τ : E →+* QpBar ℓ) (h : ImagSplit E ℓ)
    (hx : X.Geometric) (hw : X.HasWeight ι 0) (hp : Satake ι X P) :
    ∑ σ : fiber a τ, view ι P σ =
      ∑ σ : fiber a τ, predicted 0 X σ := by
  have ah := SplitAngles.angles (K := K) e' h
    (Cool.mk (hx.galInd a.f) (hw.galInd hx.finitelyRamified a.f)) τ
  rw [(hp.ind hx.finitelyRamified a).aut_eq, hx.ht_galInd, map_sum_slots] at ah
  rw [view_ind]
  exact ah

variable [GeoAPI] [SatakeAPI K] [ArchAPI K] [IndGeomAPI] [IndFrobAPI] [SplitAngles K]

private lemma observe (a : MotionArc K e' e) (τ : E →+* QpBar ℓ) (h : ImagSplit E ℓ)
    (hx : X.Geometric) (wx : X.HasWeight ι w) (hp : Satake ι X P)
    (hy : Y.Geometric) (wy : Y.HasWeight ι w) (hq : Satake ι Y Q) :
    ∑ σ : fiber a τ, Slot.diff (view ι P σ) (view ι Q σ) =
      ∑ σ : fiber a τ, Slot.diff (predicted w X σ) (predicted w Y σ) := by
  simp only [predicted_tensor hx hy]
  rw [← profile_split a τ h (hx.tensor hy.dual) (by simpa using wx.tensor wy.dual)
    (hp.tensor hq.dual)]
  simp only [Slot.diff, view, Param.archWeights_mul, Param.archWeights_dual, Multiset.map_map]
  rfl


variable [Lines K] [WeightConjugation]

lemma angles_over (a : MotionArc K e' e) (h : ImagSplit E ℓ)
    (hx : X.Geometric) (wx : X.HasWeight ι w) (hp : Satake ι X P) :
    Angles ι X P w := by
  intro σ
  let r := fun v : F →+* QpBar ℓ => v.comp a.f.base
  let τ := r σ
  let shade v := decide (r v = τ)
  have flip (i : QpBar ℓ →+* ℂ) (u v) (eq : ∀ x, i (v x) = star (i (u x))) :
      shade v = !shade u := by
    have he := color_star h.1 i (τ := r u) (υ := r v) (fun _ => eq _) τ
    simp only [shade, he, decide_not]
  obtain ⟨k, hk, slots⟩ := balanced_slots (w := -w) shade hx.ht_card
    (fun i u v eq => ⟨flip i u v eq, hx.weight_conjugate wx i eq⟩)
  refine Slot.variance (A := fun v : fiber a τ => view ι P v)
    (B := fun v => predicted w X v) (k := fun j v => lab w (k j v)) ?_ ?_
    (observe a τ h hx wx hp hx wx hp) ⟨σ,rfl⟩
  · intro v
    rw [predicted, slots, map_sum_slots]
    simp only [Multiset.map_singleton]
  · intro j
    obtain ⟨Y,Q,d,u⟩ := Lines.of_balanced (K := K) e ι w (hk j)
    simpa only [view, predicted, lab, d.angles _, u, Multiset.map_singleton] using
      observe a τ h hx wx hp d.geometric d.hasWeight d.satake


lemma propagate (h : ImagSplit E ℓ)
    (hx : X.Geometric) (wx : X.HasWeight ι w) (hp : Satake ι X P) :
    Angles ι X P w := by
  intro σ
  let τ : E →ₐ[ℚ] QpBar ℓ := IsAlgClosed.lift
  let L := σ.toRatAlgHom.fieldRange ⊔ τ.fieldRange
  have : NumberField L := joint_number σ.toRatAlgHom τ
  let s : F →+* L := σ.codRestrict L (fun x =>
    (show σ.toRatAlgHom.fieldRange ≤ L from le_sup_left) ⟨x,rfl⟩)
  let t : E →+* L := τ.toRingHom.codRestrict L (fun x =>
    (show τ.fieldRange ≤ L from le_sup_right) ⟨x,rfl⟩)
  let f : ClosureHom ℚ L := .of (algebraMap _ _)
  obtain ⟨a, ha⟩ := MotionArc.exists_arc K e f (.of s)
  obtain ⟨b, -⟩ := MotionArc.exists_arc K (.of (algebraMap ℚ E)) f (.of t)
  have g := angles_over b h (hx.galRes a.f)
    (wx.galRes hx.finitelyRamified a.f) (hp.res hx.finitelyRamified a) L.val.toRingHom
  rw [Param.archWeights_res, hx.ht_galRes, ha] at g
  exact g

variable (K)

theorem allAngles [LiftAPI K] [Weak K]
    (supply : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ (E : Type) (_ : Field E) (_ : NumberField E),
      ImagSplit E ℓ) :
    AllAngles K where
  angles {F _ _} e {ℓ _ _ _ _} hx wx := by
    obtain ⟨E, _, _, h⟩ := supply ℓ
    exact propagate h hx wx (Weak.lift K e _ hx).satake

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
