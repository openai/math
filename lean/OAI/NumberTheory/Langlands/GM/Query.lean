module

public import OAI.NumberTheory.Langlands.GM.Certificate
public import OAI.NumberTheory.Langlands.GM.Localize
public import OAI.NumberTheory.Langlands.GM.Ordinary
public import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
public import OAI.NumberTheory.Langlands.ClosureHom.Factor

/-!
# Localization query
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

variable [PeriodRings] [LocalWDData]
  {F : Type} [Field F] [NumberField F]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

open Module LAG LocalWD

variable {n : Type} [Fintype n] [DecidableEq n]
  {U : FRep (QpBar p) (AbsGal F)} {b : Basis n (QpBar p) U}
  {l : ClosureHom F K} {J : Subgroup (Gl n (QpBar p))}
  {q : AbsGal K →* J}
  {S : Type} [CommRing S] [Algebra (QpBar p) S]
  {C : Comparison (QpBar p) (AbsGal K) (LocalWeil K) S}

variable (U b l) in
structure Query (q : AbsGal K →* J) : Prop where
  geo : U.Geometric
  le : J ≤ image U b
  comp : idComp (QpBar p) (image U b) ≤ J
  eq (g) : (q g).val = action U b (l.galMap g)

namespace Query

variable (h : Query U b l q)
include h

section
omit [LocalWDData] [LocalFld K] [IsUltrametricDist K]

theorem closed : ZClosed (QpBar p) (J : Set (Gl n (QpBar p))) :=
  zClosed_of_between (closed_image U b) h.le h.comp

theorem continuous : Continuous fun g => (q g).val := by
  simp_rw [h.eq]
  exact (continuous_action U b h.geo.isContinuous).comp l.galMap.continuous

theorem iso : (U.galRes l).Iso ((taut J).comp q) :=
  iso_action (U.galRes l) b (fun g => (h.eq g).trans (Units.ext rfl))

end

section
variable [GeoAPI]

omit [LocalWDData] in
theorem taut_geo : ((taut J).comp q).LocalGeometric :=
  h.iso.localGeometric_iff.mp (good h.geo l)

omit [LocalWDData] in
theorem geometric (X : FRep (QpBar p) J) (hx : X.Algebraic) :
    (X.comp q).LocalGeometric :=
  h.taut_geo.tensorGenerated (gen_comp hx q)

theorem works (v : Valid C) : Works C q := by
  refine ⟨h.closed, ?_,fun Y hy => ⟨_,⟨v.frame (h.taut_geo.tensorGenerated hy)⟩⟩⟩
  intro X _ hd
  have ho := open_preimage h.closed le_rfl (J.subtype.comp q) h.continuous
    (fun g => (q g).property)
  refine (v.tendsto.eventually (ho.mem_nhds (one_mem _))).mono ?_
  intro j hj
  exact hd (show q _ ∈ _ from hj)

theorem baseWD [LocalWDTheory] {v : FinPlace F} (u : Refinement l v) :
    ((U.wd v).comp _ (LocalWeil.compatible_map u.j u.isom.continuous)).Iso
      ((taut J).comp q).localWD :=
  (u.restrict (h.geo.loc v)).trans ((good h.geo l).localWD_iso h.taut_geo h.iso)

end

omit [LocalWDData] [IsUltrametricDist K] in
/-- Extend local action to a global finite extension, still inside J. -/
theorem realize :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : ClosureHom F E)
      (m : ClosureHom E K) (r : AbsGal E →* J),
      q = r.comp m.galMap.toMonoidHom ∧ (U.galRes f).Iso ((taut J).comp r) := by
  let S : OpenSubgroup (AbsGal F) := ⟨J.comap (action U b),
    open_preimage (closed_image U b) h.comp (action U b)
      (continuous_action U b h.geo.isContinuous) (mem_image U b)⟩
  obtain ⟨E,_,f,hf,hS⟩ := ClosureHom.exists_range S
  let := f.base.toAlgebra
  have : Module.Finite F E := hf
  have hl : l.range ≤ f.range := by
    rw [hS]
    rintro _ ⟨g,rfl⟩
    show action U b (l.galMap g) ∈ J
    rw [← h.eq]
    exact (q g).property
  obtain ⟨m,hm⟩ := ClosureHom.exists_factor f hf l hl
  let r := ((action U b).comp f.galMap.toMonoidHom).codRestrict J (fun g =>
    show f.galMap g ∈ (S : Subgroup (AbsGal F)) by
      rw [← hS]
      exact ⟨g,rfl⟩)
  refine ⟨E,_,NumberField.of_module_finite F E, f,m,r,
    MonoidHom.ext (fun g => Subtype.ext ?_),
    iso_action (U.galRes f) b (fun _ => Units.ext rfl)⟩
  rw [h.eq, ← hm,ClosureHom.comp_galMap_apply]
  rfl

theorem tighten (v : Valid C) :
    ∃ (J' : Subgroup (Gl n (QpBar p))) (q' : AbsGal K →* J'),
      Query U b l q' ∧ Tight C q' ∧ J' ≤ J := by
  let r := J.subtype.comp q
  let w := (LocalWeil.toGalois K).toMonoidHom
  let H := idComp (QpBar p) (image U b)
  let I := H ⊔ (r.comp w).range
  have le : H ≤ I := le_sup_left
  have ij : I ≤ J := sup_le h.comp (by rintro _ ⟨g,rfl⟩; exact (q _).property)
  have ig := ij.trans h.le
  have hr : ∀ g, r g ∈ I := by
    refine fun g => (LocalWeil.denseRange_toGalois K).induction_on g ?_ ?_
    · exact (zClosed_of_between (closed_image U b) ig le).isClosed.preimage h.continuous
    · have e : (r.comp w).range ≤ I := le_sup_right
      exact fun g => e ⟨g,rfl⟩
  let q' := r.codRestrict I hr
  refine ⟨I,q',⟨h.geo,ig,le,h.eq⟩,?_,ij⟩
  intro Z hZ hZ'
  rw [idComp_eq ig le] at hZ
  refine sup_le hZ ?_
  rintro _ ⟨g,rfl⟩
  have hz := hZ' g
  rw [v.eq] at hz
  exact hz

end Query
end OAI.NumberTheory.Langlands.GM
