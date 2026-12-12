module

public import OAI.NumberTheory.Transcendence.Geo.Along.Pull
public import OAI.NumberTheory.Transcendence.Geo.Cx.HBCExact
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Peel

/-!
# Flat cohomological scalar extension on cells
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

lemma hbc_cohNat_iso_iff (α : NatX P Q) (e : B ≅ A) :
    (A.cohNat α).HBC σ ↔ (B.cohNat α).HBC σ :=
  Cx.Hom.hbc_iff_iso_square
    (pullIso P e) (pullIso Q e) (pull_linear P K e.hom) (pull_linear Q L e.hom)
    (cohNat_naturality α e.hom)

lemma hbc_cohNat_single_iff (α : NatX P Q) (X : C) :
    ((single X).cohNat α).HBC σ ↔ (α.app (op X)).HBC σ :=
  Cx.Hom.hbc_iff_iso_square (cohSingleIso P X) (cohSingleIso Q X)
    (cohSingleIso_linear P K X) (cohSingleIso_linear Q L X)
    (cohSingleIso_nat P α X)

lemma hbc_cohNat_shift (α : NatX P Q) (h : (A.cohNat α).HBC σ) (s : ℤ) :
    ((A.shift s).cohNat α).HBC σ :=
  (Cx.Hom.hbc_iff_iso_square (A.cohShiftIso P s) (A.cohShiftIso Q s)
    (cohShiftIso_linear P K s) (cohShiftIso_linear Q L s)
    (cohShiftIso_nat P s α)).mpr (h.shift _)

lemma hbc_cohNat_cone {A : Cell C} (α : NatX P Q) (f : A ⟶ B) (flat : σ.Flat)
    (h : (A.cohNat α).HBC σ) (h' : (B.cohNat α).HBC σ) :
    ((cone f).cohNat α).HBC σ := by
  let : Fact ((pull P f).Linear K) := ⟨pull_linear P K _⟩
  let : Fact ((pull Q f).Linear L) := ⟨pull_linear Q L _⟩
  exact (Cx.Hom.hbc_iff_iso_square (cohConeIso P f) (cohConeIso Q f)
    (cohConeIso_linear P K _) (cohConeIso_linear Q L _)
    (cohConeIso_nat P f α)).mpr (Cx.fiber.hbc_map _ flat h' h)

/-- Flat cohomological base change on cells follows from the vertexwise
property; the transformation need not have semilinearity hypotheses
away from the vertices used. -/
lemma hbc_cohNat (α : NatX P Q) (flat : σ.Flat)
    (h : ∀ i, (α.app (op (A.X i))).HBC σ) :
    (A.cohNat α).HBC σ := by
  refine A.attachInduction (fun _ X => (α.app (op X)).HBC σ) ?_ ?_ ?_ h
  · exact Cx.Hom.hbc_of_acyclic (fun _ _ _ => Subsingleton.elim ..)
      (fun _ => inferInstance) (fun _ => inferInstance)
  · intro M _ ih n X hX _ f
    exact hbc_cohNat_cone α f flat
      (hbc_cohNat_shift _ α ((hbc_cohNat_single_iff α X).mpr hX) _) ih
  · intro _ _ e
    exact (hbc_cohNat_iso_iff _ α e).mpr

lemma hbc_cohAlong_iff (F : C ⥤ D) (α : NatX P (F.op ⋙ R)) :
    (A.cohAlong F α).HBC σ ↔ (A.cohNat α).HBC σ :=
  Cx.Hom.hbc_iff_iso_square (Iso.refl _) (A.cohMapIso F R)
    Cx.Hom.linear_id (A.cohMapIso_linear F R L) rfl

lemma hbc_cohAlong (F : C ⥤ D) (α : NatX P (F.op ⋙ R)) (flat : σ.Flat)
    (h : ∀ i, (α.app (op (A.X i))).HBC σ) :
    (A.cohAlong F α).HBC σ :=
  (A.hbc_cohAlong_iff F α).mpr (A.hbc_cohNat α flat h)

lemma linear_coneLES {A : Cell C} (P : Cᵒᵖ ⥤ Cx) (K : Type*) [Ring K]
    (f : A ⟶ B) [ScalarF K P] : (coneLES P f).Linear K :=
  ⟨fun _ => (pull_linear P K _).H_smul, fun _ => (pull_linear P K _).H_smul,
    fun _ _ => coneδ_smul P K f⟩

end Cell

namespace Cx.NatX

attribute [local implicit_reducible] Cell.cohFunctor

variable {α : NatX P Q}

lemma HBC.cohNat (h : α.HBC σ) (flat : σ.Flat) : (A.cohNat α).HBC σ :=
  A.hbc_cohNat α flat fun _ => h _

lemma HBC.cell (h : α.HBC σ) (flat : σ.Flat) : α.cell.HBC σ :=
  fun _ => h.cohNat _ flat

lemma hbc_cell_iff (flat : σ.Flat) : α.cell.HBC σ ↔ α.HBC σ :=
  ⟨fun h X => (Cell.hbc_cohNat_single_iff α X.unop).mp (h (op _)),
   fun h => h.cell flat⟩

lemma HBC.cohAlong {F : C ⥤ D} {α : NatX P (F.op ⋙ R)}
    (h : α.HBC σ) (flat : σ.Flat) :
    (A.cohAlong F α).HBC σ :=
  A.hbc_cohAlong F α flat fun _ => h _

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

lemma IsCart.hbc_pull_iff {f : Along A B u} (hf : f.IsCart) :
    (f.pull α).HBC σ ↔ (B.cohNat α).HBC σ := by
  rw [← hbc_cohAlong_iff]
  symm
  exact Cx.Hom.hbc_iff_iso_square (Iso.refl _) (pullIso P hf.isoBC)
    Cx.Hom.linear_id (Cell.pull_linear P L f.hom) rfl

lemma IsCart.hbc_pull {f : Along A B u} (hf : f.IsCart) (flat : σ.Flat)
    (h : ∀ i, (α.app (op (B.X i))).HBC σ) :
    (f.pull α).HBC σ :=
  (hf.hbc_pull_iff α).mpr (B.hbc_cohNat α flat h)

lemma hbc_pull_shift (f : Along A B u) (h : (f.pull α).HBC σ) (s : ℤ) :
    ((f.shift s).pull α).HBC σ :=
  (Cx.Hom.hbc_iff_iso_square (B.cohShiftIso Q s) (A.cohShiftIso P s)
    (cohShiftIso_linear Q K s) (cohShiftIso_linear P L s)
    (pull_shift α f s)).mpr (h.shift _)

lemma hbc_pull_cone {a : A ⟶ A'} {b : B ⟶ B'}
    {f : Along A B u} {g : Along A' B' u} (h : f.Comm g a b) (flat : σ.Flat)
    (hf : (f.pull α).HBC σ) (hg : (g.pull α).HBC σ) :
    ((cone a b f g h).pull α).HBC σ := by
  let : Fact ((Cell.pull Q b).Linear K) := ⟨Cell.pull_linear Q K _⟩
  let : Fact ((Cell.pull P a).Linear L) := ⟨Cell.pull_linear P L _⟩
  exact (Cx.Hom.hbc_iff_iso_square (cohConeIso Q b) (cohConeIso P a)
    (cohConeIso_linear Q K _) (cohConeIso_linear P L _)
    (pull_cone α h)).mpr (Cx.fiber.hbc_map _ flat hg hf)

end Cell.Along
end OAI.NumberTheory.Transcendence
