module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.FieldClaims
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.FRep.GeomBasic
public import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.ClosureHom.Factor
import OAI.NumberTheory.Langlands.FRep.Char

/-!
# Grounds and match calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open GlobalLanglandsGroup

variable [PeriodRings]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {X Y : FRep (QpBar ℓ) (AbsGal F)}

section
omit [PeriodRings]

lemma normal_fieldMask [h : IsGalois ℚ F] (e : ClosureHom ℚ F) :
    (fieldMask e).toSubgroup.Normal := by
  apply (e.normal_range_iff e.finite).mpr
  rw [Subsingleton.elim e.base (algebraMap ℚ F)]
  exact (RingHom.isGalois_algebraMap _ _).mpr h

lemma split_fieldMask [IsGalois ℚ F] (e : ClosureHom ℚ F) (f : F →+* ℚ_[ℓ]) :
    Split (fieldMask e) ℓ := by
  intro α g
  obtain ⟨σ, rfl⟩ := ((ClosureHom.of f).comp e).exists_auto α (Subsingleton.elim ..)
  rw [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply,
    ClosureHom.comp_galMap_apply]
  exact (normal_fieldMask e).conj_mem' _ ⟨_, rfl⟩ σ

lemma Split.exists_lift (h : Split (fieldMask e) ℓ) (α : ClosureHom ℚ ℚ_[ℓ]) :
    ∃ β : ClosureHom F ℚ_[ℓ], β.comp e = α :=
  e.exists_factor e.finite α (by rintro _ ⟨x,rfl⟩; exact h α x)

lemma Split.loc_comp (h : Split (fieldMask e) ℓ) (β : ClosureHom F ℚ_[ℓ]) (g) :
    fieldMask.toAbs e (h.loc (β.comp e) g) = β.galMap g := by
  apply e.injective_galMap e.finite
  rw [fieldMask.galMap_toAbs]
  exact ClosureHom.comp_galMap_apply ..

lemma split_imag (e : ClosureHom ℚ F) (h : ImagSplit F ℓ) :
    Split (fieldMask e) ℓ :=
  have := h.1.galois
  split_fieldMask e h.2.some

end

namespace Cool
variable [GeoAPI]

lemma zero : Cool ι (0 : FRep (QpBar ℓ) (AbsGal F)) :=
  ⟨FRep.geometric_zero, FRep.hasWeight_zero⟩

lemma one : Cool ι (1 : FRep (QpBar ℓ) (AbsGal F)) :=
  ⟨FRep.geometric_one, FRep.hasWeight_one⟩

lemma prod (hx : Cool ι X) (hy : Cool ι Y) : Cool ι (X.prod Y) :=
  ⟨hx.geom.prod hy.geom, hx.wt.prod hy.wt⟩

lemma tensor (hx : Cool ι X) (hy : Cool ι Y) : Cool ι (X.tensor Y) :=
  ⟨hx.geom.tensor hy.geom, by simpa only [add_zero] using hx.wt.tensor hy.wt⟩

lemma dual (hx : Cool ι X) : Cool ι X.dual :=
  ⟨hx.geom.dual, by simpa only [neg_zero] using hx.wt.dual⟩

lemma ses {Z : FRep (QpBar ℓ) (AbsGal F)} (hy : Cool ι Y) (r : X.SES Y Z) :
    Cool ι X ∧ Cool ι Z :=
  have h := r.geometric hy.geom
  have hw := r.hasWeight_iff.mp hy.wt
  ⟨⟨h.1, hw.1⟩, ⟨h.2, hw.2⟩⟩

end Cool

namespace Ground

variable (K)

lemma rat [WeakBase K] (e : ClosureHom ℚ ℚ) (ι : QpBar ℓ ≃+* ℂ) :
    Ground K e ι :=
  have : ∀ a : Algebra ℚ ℚ, @IsGalois ℚ _ ℚ _ a := by
    intro a
    rw [Subsingleton.elim a (Algebra.id ℚ)]
    exact IsGalois.self ℚ
  ⟨normal_fieldMask e, split_fieldMask _ (algebraMap ℚ _),
   fun hx => WeakBase.rat K e hx.geom hx.wt⟩

lemma imag [WeakBase K] (e : ClosureHom ℚ F) (ι : QpBar ℓ ≃+* ℂ) (h : ImagSplit F ℓ) :
    Ground K e ι :=
  have := h.1.galois
  ⟨normal_fieldMask e, split_imag _ h,
   fun hx => WeakBase.imag K e ι h.1 hx.geom⟩

variable {K} [LiftAPI K]
variable (g : Ground K e ι)
include g

lemma sat (hx : Cool ι X) : Satake ι X (aut K e ι X) := (g.lift hx).satake

lemma dim (hx : Cool ι X) : (aut K e ι X).dim = X.dim := (g.sat hx).dim

lemma simple (hx : Cool ι X) : (aut K e ι X).Simple ↔ X.Simple := (g.lift hx).simple_iff

lemma flat (hx : Cool ι X) : (aut K e ι X).TimeTrivial := (g.lift hx).timeTrivial_zero hx.wt

variable [SatakeAPI K]

lemma unitary (hx : Cool ι X) : (aut K e ι X).Unitary := by
  simpa using ((g.sat hx).hasWeight_iff 0).mpr hx.wt

lemma prod (hx : Cool ι X) (hy : Cool ι Y) :
    aut K e ι (X.prod Y) = aut K e ι X + aut K e ι Y :=
  ((g.sat hx).prod (g.sat hy)).aut_eq

lemma ses {Z : FRep (QpBar ℓ) (AbsGal F)}
    (hx : Cool ι X) (hz : Cool ι Z) (r : X.SES Y Z) :
    aut K e ι Y = aut K e ι X + aut K e ι Z :=
  (((g.sat hx).prod (g.sat hz)).of_char (by rw [r.char, FRep.char_prod])).aut_eq

lemma tensor (hx : Cool ι X) (hy : Cool ι Y) :
    aut K e ι (X.tensor Y) = aut K e ι X * aut K e ι Y :=
  ((g.sat hx).tensor (g.sat hy)).aut_eq

lemma dual (hx : Cool ι X) :
    aut K e ι X.dual = (aut K e ι X).dual :=
  (g.sat hx).dual.aut_eq

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Ground
