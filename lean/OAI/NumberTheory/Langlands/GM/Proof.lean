module

public import OAI.NumberTheory.Langlands.GM.Certificate
public import OAI.NumberTheory.Langlands.ComparisonAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayTheorem
public import OAI.NumberTheory.Langlands.GM.Rational
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.LocalWDAPI
import OAI.NumberTheory.Langlands.GM.Exceptional
import OAI.NumberTheory.Langlands.GM.Query
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.WD.FssOps

/-!
# Arithmetic deduction of the certificate theorem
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

open WeightMonodromy

variable [GeoAPI] [LocalWDTheory]
variable (hg : U.Geometric) (hs : U.Semisimple)

include hg hs in
private theorem base_fss [AwayTheorem] (v : FinPlace F) (hp : v.p.val ≠ p) :
    (U.wd v).Fss := by
  refine hs.induction (P := fun X => X.Geometric → (X.wd v).Fss) ?_ ?_ ?_ hg
  · intro X Y e ih hy
    have hx := e.geometric_iff.mpr hy
    exact (hx.wd_iso hy e v).fss_iff.mp (ih hx)
  · intro _
    rw [(FRep.wd_zero v).fss_iff]
    simp
  · intro X Y s _ ih h
    obtain ⟨hx,hy⟩ := FRep.geometric_prod_iff.mp h
    rw [(hx.wd_prod hy v).fss_iff,WD.fss_prod_iff]
    exact ⟨(AwayTheorem.away hx s).fss _ hp,ih hy⟩

omit [PeriodRings] [LocalWDData] [GeoAPI] [LocalWDTheory] in
private theorem unram {W W' k : Type} [Group W] [Group W'] [TopologicalSpace W]
    [TopologicalSpace W'] [WeilDegree W] [WeilDegree W'] [Field k] [CharZero k]
    {φ : W' →* W} {hφ : WeilDegree.Compatible φ}
    {D : WD k W} {D' : WD k W'}
    (h : D.Unramified) (e : (D.comp φ hφ).Iso D') : D'.Unramified := by
  obtain ⟨e⟩ := e
  constructor
  · refine LinearMap.ext fun y => ?_
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← e.map_N]
    change e (D.N x) = 0
    rw [h.1]
    exact map_zero e
  · intro g hg
    have e₀ : (D.comp φ hφ).r.ρ g = 1 := h.2 (hφ.inertia_iff.mpr hg)
    show D'.r.ρ g = 1
    refine LinearMap.ext fun y => ?_
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← e.intertwine,e₀]
    rfl

omit [NumberField F] [PeriodRings] [LocalWDData] [GeoAPI] [LocalWDTheory] in
private theorem seed (U : FRep (QpBar p) (AbsGal F)) : U.withTate.TensorGenerated U :=
  .sub .self ⟨U.inl _, fun _ _ h => congrArg Prod.fst h⟩

variable {ι : AlgClosure ℚ →+* QpBar p} {E : IntermediateField ℚ (AlgClosure ℚ)}

private theorem local_char
    {Y : FRep (QpBar p) (AbsGal F)}
    (good : ∀ v, (Y.loc v).LocalGeometric)
    (models : ∀ v, DefinedWD ι E (Y.wd v)) (l : ClosureHom F K)
    (w : LocalWeil K) :
    (Y.galRes l).localWD.r.char w ∈ E.toSubfield.map ι := by
  obtain ⟨v,⟨u⟩⟩ := refinement l
  obtain ⟨D,hD⟩ := models v
  rw [← (u.restrict (good v)).r.char]
  change (Y.wd v).r.char _ ∈ _
  rw [← display_char hD]
  exact ⟨_,(D.r.char _).property,rfl⟩

private theorem query_char
    (h : Query U b l q) (uf : U.UniformWDField ι E)
    (X : FRep (QpBar p) J) (hx : X.Algebraic) (w : LocalWeil K) :
    (X.comp q).localWD.r.char w ∈ E.toSubfield.map ι := by
  obtain ⟨F',_,_,f,m,r,rfl,hi⟩ := h.realize
  have g := hi.tensorGenerated.trans (gen_comp hx r)
  exact local_char (Y := X.comp r)
    (fun v => label_good h.geo g v.loc)
    (uf f ((seed _).trans g)) m w

variable {B : Subfield (QpBar p)}

include hs in
private theorem at_good [AwayTheorem]
    (h : Query U b l q) (uf : U.UniformWDField ι E)
    (r : Rational B (image U b)) (le : E.toSubfield.map ι ≤ B)
    {v : FinPlace F} (u : Refinement l v) (hv : U.Good v)
    (valid : Valid C) : HasGood C q B := by
  obtain ⟨I,q',h',ht,ij⟩ := h.tighten valid
  refine HasGood.up (p := q') ?_ ij (fun g => (h.eq g).trans (h'.eq g).symm) (h.works valid)
  have iso := h'.baseWD u
  apply ordinary (h'.works valid) ht (valid.frame h'.taut_geo)
    (unram (h.geo.wd_unramified hv) iso)
    (iso.fss_iff.mp ((base_fss h.geo hs v hv.1).comp _ _))
    (r.splits h'.le h'.comp)
  intro X hx
  exact ⟨_, ⟨valid.frame (h'.geometric X hx)⟩, le (query_char h' uf X hx _)⟩

private theorem at_bad (h : Query U b l q)
    {v : FinPlace F} (u : Refinement l v)
    (bank : Bank (image U b) (U.wd v) B)
    (valid : Valid C) : HasGood C q B :=
  bank (h.works valid) h.le h.comp (valid.frame h.taut_geo)
    inferInstance (h.baseWD u)

include hg in
omit [GeoAPI] in
private theorem banks (uf : U.UniformWDField ι E)
    (he : FiniteDimensional ℚ E)
    (t : Transverse (image U b)) :
    ∃ L, NF L ∧ ∀ v, ¬U.Good v → Bank (image U b) (U.wd v) L := by
  have models := uf (.id F) (seed _)
  rw [FRep.galRes_id] at models
  have one (v : FinPlace F) : ∃ L, NF L ∧ Bank (image U b) (U.wd v) L := by
    obtain ⟨D,hD⟩ := models v
    have dim : finrank (QpBar p) (U.wd v) = Fintype.card n :=
      (hg.wd_dim v).trans (finrank_eq_card_basis b)
    exact model_bank t (closed_image ..) dim _ D hD
      (NF.map (B := E.toSubfield) he ι)
      (fun x => ⟨_,x.property,rfl⟩)
  have hf : Set.Finite {v | ¬U.Good v} := hg.eventually_good
  have := hf.to_subtype
  obtain ⟨L,hL,h⟩ := NF.collect _ (fun v : {v | ¬U.Good v} => one v)
  refine ⟨L,hL,fun v hv => ?_⟩
  obtain ⟨_,le,_,bank⟩ := h ⟨v,hv⟩
  exact bank.mono le

variable [AwayTheorem]

include hg hs in
private theorem cert (uf : U.UniformWDField ι E)
    (r : Rational B (image U b))
    (le : E.toSubfield.map ι ≤ B)
    (bank : ∀ v, ¬U.Good v → Bank (image U b) (U.wd v) B) :
    Certificate U b B where
  models hj hi := ⟨(r.splits hj hi).stable,fun _ => (r.splits hj hi).model⟩
  localize {J} hj hi _ _ _ _ l q eq := by
    have h : Query U b l q := ⟨hg,hj,hi,eq⟩
    obtain ⟨v,⟨u⟩⟩ := refinement l
    refine ⟨h.geometric,?_⟩
    intro _ _ _ _ valid
    by_cases hv : U.Good v
    · exact at_good hs h uf r le u hv valid
    · exact at_bad h u (bank v hv) valid

theorem certificateTheorem [UniformModels]
    (api : ∀ p [Fact (Nat.Prime p)], RationalAPI (QpBar p)) :
    CertificateTheorem := by
  intro F _ _ p _ U hg hs
  obtain ⟨b,B,hb,r⟩ := rational_basis U (finBasis _ _) (api p) hs
  let i : AlgClosure ℚ →ₐ[ℚ] QpBar p := IsAlgClosed.lift
  obtain ⟨E,he,uf⟩ := UniformModels.field i.toRingHom hg hs
  obtain ⟨L,hL,bank⟩ := banks hg uf he r.transverse
  have nf := NF.map (B := E.toSubfield) he i.toRingHom
  exact ⟨b,_,hb.sup (nf.sup hL),
    cert hg hs uf (r.mono le_sup_left) (le_sup_left.trans le_sup_right)
      (fun v hv => Bank.mono (bank v hv) (le_sup_right.trans le_sup_right))⟩

end OAI.NumberTheory.Langlands.GM
