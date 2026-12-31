module

public import OAI.NumberTheory.Langlands.GM.Place
public import OAI.NumberTheory.Langlands.WeightMonodromy.ComparisonStatement
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.WD.MapReflection
import OAI.NumberTheory.Langlands.FRep.GeomBasic

/-!
# Specialization of group models in a family
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open WeightMonodromy Module

variable [PeriodRings] [LocalWDData]
  {F : Type} [Field F] [NumberField F]

section

variable {p : ℕ} [Fact p.Prime] (X : FRep (QpBar p) (AbsGal F))

omit [PeriodRings] [LocalWDData] in
private theorem augment {L : Type} [Field L] [NumberField L]
    (f : ClosureHom F L) :
    (X.galRes f).withTate = X.withTate.galRes f := by
  rw [FRep.withTate, FRep.withTate, FRep.galRes_prod, FRep.galRes_tateLine]

private theorem augment_cert [GeoAPI] (cert : CertificateTheorem)
    (hg : X.Geometric) (hs : X.Semisimple) (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ (b : Basis (Fin X.withTate.dim) (QpBar p) X.withTate)
      (E : IntermediateField ℚ (AlgClosure ℚ)), FiniteDimensional ℚ E ∧
      Certificate X.withTate b (E.toSubfield.map ι) := by
  obtain ⟨b,B,h,c⟩ := cert X.withTate
    (hg.prod (FRep.geometric_tateLine _))
    (hs.prod (FRep.simple_line _).semisimple)
  let E := number (B.comap ι)
  refine ⟨b,E,h.comap ι,?_⟩
  have e : E.toSubfield.map ι = B := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩; exact hx
    · intro x hx
      let := ι.toAlgebra
      have : IsScalarTower ℚ (AlgClosure ℚ) (QpBar p) :=
        IsScalarTower.of_algebraMap_eq (fun q => (ι.toRatAlgHom.commutes q).symm)
      have hm : x ∈ algebraicClosure (AlgClosure ℚ) (QpBar p) :=
        mem_algebraicClosure_iff.mpr (@IsAlgebraic.tower_top ℚ _ _ _ _ _ _ _ _ this _ (h.algebraic hx))
      rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
        (algebraicClosure (AlgClosure ℚ) (QpBar p))] at hm
      obtain ⟨y,rfl⟩ := hm
      exact ⟨y,hx,rfl⟩
  rwa [e]

end

open FRep

variable {a : TraceMember F} {E D : IntermediateField ℚ (AlgClosure ℚ)}

private theorem compat_larger (h : Compatible a E) (le : E ≤ D) : Compatible a D where
  self := h.self
  geometric := h.geometric
  match_classes := h.match_classes
  label := h.label
  labels_ht := h.labels_ht
  model v := by
    obtain ⟨X,hx⟩ := h.model v
    exact ⟨X.map (IntermediateField.inclusion le).toRingHom,fun hb =>
      (X.map_map _ _).trans (hx hb)⟩
  model_label := by
    intro b hb K _ _ f V hv v
    obtain ⟨X,hx,hy⟩ := h.model_label hb f hv v
    exact ⟨X.map (IntermediateField.inclusion le).toRingHom,
      (X.map_map _ _).trans hx,
      fun hc _ hw m => (X.map_map _ _).trans (hy hc hw m)⟩

abbrev AugBasis (a : TraceMember F) :=
  Basis (Fin a.X.withTate.dim) (QpBar a.p) a.X.withTate

/-- The Group Models conclusion for a family and choices of basis and field. -/
structure Family (a : TraceMember F) (b : AugBasis a) (E : IntermediateField ℚ (AlgClosure ℚ)) :
    Prop where
  finite : FiniteDimensional ℚ E
  cert : Certificate a.X.withTate b (E.toSubfield.map a.ι)
  compatible : Compatible a E

theorem family_proof [GeoAPI] [ExactLocalCompatibility] (cert : CertificateTheorem)
    (a : TraceMember F) (hg : a.X.Geometric) : ∃ b E, Family a b E := by
  obtain ⟨b,D,d,h⟩ := augment_cert _ cert hg a.ok.semisimple a.ι
  obtain ⟨E,e,c⟩ := ExactLocalCompatibility.main a hg
  have le : D.toSubfield.map a.ι ≤ (D ⊔ E).toSubfield.map a.ι := by
    rintro _ ⟨x,hx,rfl⟩; exact ⟨x,(show D ≤ D ⊔ E from le_sup_left) hx,rfl⟩
  refine ⟨b,D ⊔ E,IntermediateField.finiteDimensional_sup D E,⟨?_,?_⟩,compat_larger c le_sup_right⟩
  · intro J hj hi
    obtain ⟨s,m⟩ := h.models hj hi
    exact ⟨s.mono le, fun V hv => (m V hv).mono le⟩
  · intro J hj hi K _ _ _ l q hq
    obtain ⟨g,r⟩ := h.localize hj hi l hq
    exact ⟨g,fun v => (r v).mono le⟩

namespace Family

variable {b : AugBasis a} (h : Family a b E)
  {L : Type} [Field L] [NumberField L] (f : ClosureHom F L)

variable (b) in
omit [PeriodRings] [LocalWDData] in
/-- Comparison labels at reference member are precisely the algebraic modules. -/
theorem label_iff (V : FRep (QpBar a.p) (AbsGal L)) :
    a.Label f V ↔
      ∃ X : FRep (QpBar a.p) (image (a.X.withTate.galRes f) b), X.Algebraic ∧
        X.comp (gal (a.X.withTate.galRes f) b) = V := by
  rw [TraceMember.Label, augment]
  exact labels ..

include h

theorem covers {c : TraceMember F} (hc : a.Agrees c)
    {W} (hw : c.Label f W) :
    ∃ X : FRep (QpBar a.p) (image (a.X.withTate.galRes f) b), X.Algebraic ∧
      (X.comp (gal (a.X.withTate.galRes f) b)).SameTrace a.ι W c.ι := by
  obtain ⟨V,hv,m⟩ := (h.compatible.match_classes h.compatible.self hc f).with_tate.back hw
  obtain ⟨X,hx,rfl⟩ := (label_iff b f V).mp hv
  exact ⟨X,hx,m⟩

/-- In any realization basis for a module, evaluation gives a model
(literal matrices under extension to the reference member) for all
corresponding local pairs of Theorem B. -/
theorem simultaneous (w : FinPlace L) {v : Convention w.Comp a.p}
    (P : Place (a.X.withTate.galRes f) b w v (E.toSubfield.map a.ι))
    {X : FRep (QpBar a.p) (image (a.X.withTate.galRes f) b)} (hx : X.Algebraic)
    {n : Type} [Fintype n] [DecidableEq n] {d : Basis n (QpBar a.p) X}
    (hd : Realizes (E.toSubfield.map a.ι) X d) :
    let V := X.comp (gal (a.X.withTate.galRes f) b)
    ∃ (Z : WD E (LocalWeil w.Comp)), ∃ d₀,
      Displays (a.ι.comp (algebraMap E (AlgClosure ℚ))) Z d₀ (V.wd w) (P.basis hx d) ∧
      ∀ {c : TraceMember F}, a.Agrees c → ∀ {W}, c.Label f W → V.SameTrace a.ι W c.ι →
        (Z.map (c.ι.comp (algebraMap E (AlgClosure ℚ)))).Iso (W.wd w) := by
  intro V
  obtain ⟨Z,d₀,r⟩ := P.displays hx d hd (a.ι.comp (algebraMap E (AlgClosure ℚ))) (by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩)
  refine ⟨Z,d₀,r,?_⟩
  obtain ⟨Y,y,j⟩ := h.compatible.model_label h.compatible.self f
    ((label_iff b f V).mpr ⟨X,hx,rfl⟩) w
  have e : Z.Iso Y := (r.iso.trans y.symm).of_map
  intro c hc W hw m
  exact (e.map _).trans (j hc hw m)

end Family
end OAI.NumberTheory.Langlands.GM
