module

public import OAI.NumberTheory.Transcendence.Geo.Along.HBC
public import OAI.NumberTheory.Transcendence.Geo.QC.HFinite
public import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Peel

/-!
# Derived scalar extension and finiteness on cells
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence

open Cx (NatX ScalarF)
attribute [local instance] Cx.ScalarF.comp'

variable {K L : Type*} [CommRing K] [CommRing L] {σ : K →+* L}

section

variable {C D : Type*} [Category* C] [Category* D]
  {P : Cᵒᵖ ⥤ Cx} [ScalarF K P]
  {Q : Cᵒᵖ ⥤ Cx} [ScalarF L Q]
  {R : Dᵒᵖ ⥤ Cx} [ScalarF L R]
  (A : Cell C) {B : Cell C}

namespace Cell

lemma rbc_cohNat_iso_iff (α : NatX P Q) (e : B ≅ A) :
    (A.cohNat α).RBC σ ↔ (B.cohNat α).RBC σ :=
  Cx.Hom.rbc_iff_iso_square
    (pullIso P e) (pullIso Q e) (pull_linear P K e.hom) (pull_linear Q L e.hom)
    (cohNat_naturality α e.hom)

lemma rbc_cohNat_single_iff (α : NatX P Q) (X : C) :
    ((single X).cohNat α).RBC σ ↔ (α.app (op X)).RBC σ :=
  Cx.Hom.rbc_iff_iso_square (cohSingleIso P X) (cohSingleIso Q X)
    (cohSingleIso_linear P K X) (cohSingleIso_linear Q L X)
    (cohSingleIso_nat P α X)

lemma rbc_cohNat_shift (α : NatX P Q) (h : (A.cohNat α).RBC σ) (s : ℤ) :
    ((A.shift s).cohNat α).RBC σ :=
  (Cx.Hom.rbc_iff_iso_square (A.cohShiftIso P s) (A.cohShiftIso Q s)
    (cohShiftIso_linear P K s) (cohShiftIso_linear Q L s)
    (cohShiftIso_nat P s α)).mpr (h.shift _)

lemma rbc_cohNat_cone {A : Cell C} (α : NatX P Q) (f : A ⟶ B)
    (h : (A.cohNat α).RBC σ) (h' : (B.cohNat α).RBC σ) :
    ((cone f).cohNat α).RBC σ := by
  let : Fact ((pull P f).Linear K) := ⟨pull_linear P K _⟩
  let : Fact ((pull Q f).Linear L) := ⟨pull_linear Q L _⟩
  exact (Cx.Hom.rbc_iff_iso_square (cohConeIso P f) (cohConeIso Q f)
    (cohConeIso_linear P K _) (cohConeIso_linear Q L _)
    (cohConeIso_nat P f α)).mpr (Cx.fiber.rbc_map _ h' h)

/-- Derived base change on cells follows from the vertexwise
property; the transformation need not have semilinearity hypotheses
away from the vertices used. -/
lemma rbc_cohNat (α : NatX P Q)
    (h : ∀ i, (α.app (op (A.X i))).RBC σ) :
    (A.cohNat α).RBC σ := by
  refine A.attachInduction (fun _ X => (α.app (op X)).RBC σ) ?_ ?_ ?_ h
  · exact Cx.Hom.RBC.of_acyclic (fun _ _ _ => Subsingleton.elim ..)
      (fun _ => inferInstance) (fun _ => inferInstance)
  · intro M _ ih n X hX _ f
    exact rbc_cohNat_cone α f
      (rbc_cohNat_shift _ α ((rbc_cohNat_single_iff α X).mpr hX) _) ih
  · intro _ _ e
    exact (rbc_cohNat_iso_iff _ α e).mpr

lemma rbc_cohAlong_iff (F : C ⥤ D) (α : NatX P (F.op ⋙ R)) :
    (A.cohAlong F α).RBC σ ↔ (A.cohNat α).RBC σ :=
  Cx.Hom.rbc_iff_iso_square (Iso.refl _) (A.cohMapIso F R)
    Cx.Hom.linear_id (A.cohMapIso_linear F R L) rfl

lemma rbc_cohAlong (F : C ⥤ D) (α : NatX P (F.op ⋙ R))
    (h : ∀ i, (α.app (op (A.X i))).RBC σ) :
    (A.cohAlong F α).RBC σ :=
  (A.rbc_cohAlong_iff F α).mpr (A.rbc_cohNat α h)

end Cell

namespace Cx.NatX

attribute [local implicit_reducible] Cell.cohFunctor

variable {α : NatX P Q}

lemma RBC.cohNat (h : α.RBC σ) : (A.cohNat α).RBC σ :=
  A.rbc_cohNat α fun _ => h _

lemma RBC.cell (h : α.RBC σ) : α.cell.RBC σ :=
  fun _ => h.cohNat _

lemma rbc_cell_iff : α.cell.RBC σ ↔ α.RBC σ :=
  ⟨fun h X => (Cell.rbc_cohNat_single_iff α X.unop).mp (h (op _)),
   fun h => h.cell⟩

lemma RBC.cohAlong {F : C ⥤ D} {α : NatX P (F.op ⋙ R)}
    (h : α.RBC σ) :
    (A.cohAlong F α).RBC σ :=
  A.rbc_cohAlong F α fun _ => h _

end Cx.NatX
end

namespace Cell.Along

open AlgebraicGeometry SFT

universe u
variable {S T : Scheme.{u}}
  {A A' : Cell (SFT S)} {B B' : Cell (SFT T)}
  {u : S ⟶ T}
  {P : (SFT S)ᵒᵖ ⥤ Cx} [ScalarF L P]
  {Q : (SFT T)ᵒᵖ ⥤ Cx} [ScalarF K Q]
  (α : NatX Q ((baseChangeFunctor u).op ⋙ P))

lemma IsCart.rbc_pull_iff {f : Along A B u} (hf : f.IsCart) :
    (f.pull α).RBC σ ↔ (B.cohNat α).RBC σ := by
  rw [← rbc_cohAlong_iff]
  symm
  exact Cx.Hom.rbc_iff_iso_square (Iso.refl _) (pullIso P hf.isoBC)
    Cx.Hom.linear_id (Cell.pull_linear P L f.hom) rfl

lemma IsCart.rbc_pull {f : Along A B u} (hf : f.IsCart)
    (h : ∀ i, (α.app (op (B.X i))).RBC σ) :
    (f.pull α).RBC σ :=
  (hf.rbc_pull_iff α).mpr (B.rbc_cohNat α h)

lemma rbc_pull_shift (f : Along A B u) (h : (f.pull α).RBC σ) (s : ℤ) :
    ((f.shift s).pull α).RBC σ :=
  (Cx.Hom.rbc_iff_iso_square (B.cohShiftIso Q s) (A.cohShiftIso P s)
    (cohShiftIso_linear Q K s) (cohShiftIso_linear P L s)
    (pull_shift α f s)).mpr (h.shift _)

lemma rbc_pull_cone {a : A ⟶ A'} {b : B ⟶ B'}
    {f : Along A B u} {g : Along A' B' u} (h : f.Comm g a b)
    (hf : (f.pull α).RBC σ) (hg : (g.pull α).RBC σ) :
    ((cone a b f g h).pull α).RBC σ := by
  let : Fact ((Cell.pull Q b).Linear K) := ⟨Cell.pull_linear Q K _⟩
  let : Fact ((Cell.pull P a).Linear L) := ⟨Cell.pull_linear P L _⟩
  exact (Cx.Hom.rbc_iff_iso_square (cohConeIso Q b) (cohConeIso P a)
    (cohConeIso_linear Q K _) (cohConeIso_linear P L _)
    (pull_cone α h)).mpr (Cx.fiber.rbc_map _ hg hf)

end Cell.Along

namespace Cell
variable {C : Type*} [Category* C] {A B : Cell C}
  (P : Cᵒᵖ ⥤ Cx) [ScalarF K P]

lemma isHFinite_iso_iff (e : A ≅ B) :
    (A.coh P).IsHFinite K ↔ (B.coh P).IsHFinite K :=
  ((Cx.iso_qiso (pullIso P e)).isHFinite_iff (pull_linear P K e.hom)).symm

lemma isHFinite_single_iff (X : C) :
    ((single X).coh P).IsHFinite K ↔ (P.obj (op X)).IsHFinite K :=
  (Cx.iso_qiso (cohSingleIso P X)).isHFinite_iff (cohSingleIso_linear P K X)

lemma isHFinite_shift (h : (A.coh P).IsHFinite K) (s : ℤ) :
    ((A.shift s).coh P).IsHFinite K :=
  ((Cx.iso_qiso (A.cohShiftIso P s)).isHFinite_iff
    (cohShiftIso_linear P K s)).mpr (h.shift _)

variable [IsNoetherianRing K]

lemma isHFinite_cone (f : A ⟶ B) (h : (A.coh P).IsHFinite K)
    (h' : (B.coh P).IsHFinite K) : ((cone f).coh P).IsHFinite K :=
  (linear_coneLES P K f).left_isHFinite h' h

/-- Finite cohomology on all constituents implies finite cohomology of
the cell. -/
lemma isHFinite_coh (A : Cell C) (h : ∀ i, (P.obj (op (A.X i))).IsHFinite K) :
    (A.coh P).IsHFinite K := by
  refine A.attachInduction (fun _ X => (P.obj (op X)).IsHFinite K) ?_ ?_ ?_ h
  · exact Cx.Acyclic.isHFinite (fun _ => inferInstance) K
  · intro M _ ih n X hX _ f
    exact isHFinite_cone P f
      (isHFinite_shift P ((isHFinite_single_iff P X).mpr hX) _) ih
  · intro _ _ e
    exact (isHFinite_iso_iff P e).mp

end Cell
end OAI.NumberTheory.Transcendence
