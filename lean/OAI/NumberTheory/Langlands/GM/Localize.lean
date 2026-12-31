module

public import OAI.NumberTheory.Langlands.FRep.LocalBasic
public import OAI.NumberTheory.Langlands.FRep.LocalGeometric.ResAPI
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.PlacesCenter
public import OAI.NumberTheory.Langlands.Place.Map
public import OAI.NumberTheory.Langlands.FRep.ResBasic
public import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic

/-!
# Localizing into any local field
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

variable
  {F : Type} [Field F] [NumberField F]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

/-- Making an arbitrary localization subordinate to a canonical one (up to
global conjugation). -/
structure Refinement (l : ClosureHom F K) (v : FinPlace F) where
  j : ClosureHom v.Comp K
  isom : Isometry j.base
  eq : (j.comp v.loc).base = l.base

theorem refinement (l : ClosureHom F K) :
    ∃ v, Nonempty (Refinement l v) := by
  obtain ⟨v,_,h⟩ := FinPlace.exists_of_hom l.base _ (norm_resChar K)
  refine ⟨v,⟨⟨.of (v.toPlace.extend l.base h),v.toPlace.isometry_extend l.base h,?_⟩⟩⟩
  exact RingHom.ext fun _ => v.toPlace.extend_algebraMap l.base h _

variable {X : FRep (QpBar p) (AbsGal F)}

namespace Refinement

variable {l : ClosureHom F K} {v : FinPlace F}
    (u : Refinement l v)

omit [LocalFld K] [IsUltrametricDist K] in
theorem iso : ((X.loc v).galRes u.j).Iso (X.galRes l) := by
  rw [FRep.loc,FRep.galRes_galRes]
  exact X.galRes_iso_of_base u.eq

variable [PeriodRings] [GeoAPI]

include u in
theorem good (hv : (X.loc v).LocalGeometric) : (X.galRes l).LocalGeometric :=
  u.iso.localGeometric_iff.mp (hv.galRes u.j u.isom)

theorem restrict [LocalWDData] [LocalWDTheory] (hv : (X.loc v).LocalGeometric) :
    ((X.wd v).comp _ (LocalWeil.compatible_map u.j u.isom.continuous)).Iso
      (X.galRes l).localWD :=
  (hv.localWD_galRes u.j u.isom).symm.trans
    ((hv.galRes u.j u.isom).localWD_iso (u.good hv) u.iso)

end Refinement

variable [PeriodRings] [GeoAPI]

theorem good (h : X.Geometric) (l : ClosureHom F K) :
    (X.galRes l).LocalGeometric := by
  obtain ⟨v,⟨u⟩⟩ := refinement l
  exact u.good (h.loc v)

variable {E : Type} [Field E]
  {f : ClosureHom F E} {Y : FRep (QpBar p) (AbsGal E)}

theorem label_good (h : X.Geometric) (hy : (X.galRes f).TensorGenerated Y)
    (l : ClosureHom E K) : (Y.galRes l).LocalGeometric := by
  have hu : ((X.galRes f).galRes l).LocalGeometric :=
    FRep.galRes_galRes X f l ▸ good h (l.comp f)
  exact hu.tensorGenerated (hy.comp _)

end OAI.NumberTheory.Langlands.GM
