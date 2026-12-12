module

public import OAI.NumberTheory.Transcendence.Geo.Log.Subtheory
import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug

/-!
# Form-degree cutoff

`derivedF p`: theory of derived sections of forms cut below degree
`p`. `incF` into all, `leF` between cutoffs, `intoF` from the analogous
`sectionsF`.

For performance consider:

    open OAI.NumberTheory.Transcendence.DiffSpace
    attribute [local irreducible]
      derived sections into
      derivedF sectionsF incF leF intoF incΓF leΓF
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.DiffSpace

variable {p q r : ℤ}

@[implicit_reducible]
def formDegree (p : ℤ) : deRham.Subtheory := deRham.cut p

lemma formDegree_antitone : Antitone formDegree := deRham.cut_antitone

/-! ## Derived sections -/

@[implicit_reducible]
def derivedF (p : ℤ) : Theory := (formDegree p).sh.hyper

def incF (p : ℤ) : TheoryMap (derivedF p) derived :=
  (formDegree p).ι.hyper

def leF (h : p ≤ q) : TheoryMap (derivedF q) (derivedF p) :=
  (SheafTheory.Subtheory.inclusion (formDegree_antitone h)).hyper

section

attribute [local irreducible] SheafTheory.hyper SheafTheory.Hom.hyper

@[simp] lemma leF_refl : leF (le_refl p) = .id _ := by
  rw [leF, SheafTheory.Subtheory.inclusion_refl, SheafTheory.Hom.hyper_id]; rfl

@[simp] lemma leF_trans (h : p ≤ q) (k : q ≤ r) :
    (leF h).comp (leF k) = leF (h.trans k) := by
  rw [leF, leF, leF, ← SheafTheory.Hom.hyper_comp, SheafTheory.Subtheory.inclusion_comp]

@[simp] lemma incF_leF (h : p ≤ q) : (incF p).comp (leF h) = incF q := by
  rw [incF, incF, leF, ← SheafTheory.Hom.hyper_comp, SheafTheory.Subtheory.ι_inclusion]

end

/-! ## Global sections -/

@[implicit_reducible]
def sectionsF (p : ℤ) : Theory := (formDegree p).sh.global

def incΓF (p : ℤ) : TheoryMap (sectionsF p) sections :=
  (formDegree p).ι.global

def leΓF (h : p ≤ q) : TheoryMap (sectionsF q) (sectionsF p) :=
  (SheafTheory.Subtheory.inclusion (formDegree_antitone h)).global

section

attribute [local irreducible] SheafTheory.global SheafTheory.Hom.global

@[simp] lemma leΓF_refl : leΓF (le_refl p) = .id _ := by
  rw [leΓF, SheafTheory.Subtheory.inclusion_refl, SheafTheory.Hom.global_id]; rfl

@[simp] lemma leΓF_trans (h : p ≤ q) (k : q ≤ r) :
    (leΓF h).comp (leΓF k) = leΓF (h.trans k) := by
  rw [leΓF, leΓF, leΓF, ← SheafTheory.Hom.global_comp, SheafTheory.Subtheory.inclusion_comp]

@[simp] lemma incΓF_leΓF (h : p ≤ q) : (incΓF p).comp (leΓF h) = incΓF q := by
  rw [incΓF, incΓF, leΓF, ← SheafTheory.Hom.global_comp, SheafTheory.Subtheory.ι_inclusion]

end

def intoF (p : ℤ) : TheoryMap (sectionsF p) (derivedF p) :=
  (formDegree p).sh.into

section

attribute [local irreducible]
  SheafTheory.hyper SheafTheory.Hom.hyper
  SheafTheory.global SheafTheory.Hom.global
  SheafTheory.into

lemma incF_intoF (p : ℤ) : (incF p).comp (intoF p) = into.comp (incΓF p) :=
  (formDegree p).ι.into

lemma leF_intoF (h : p ≤ q) : (leF h).comp (intoF q) = (intoF p).comp (leΓF h) :=
  (SheafTheory.Subtheory.inclusion (formDegree_antitone h)).into

end

/-! ## Bounds -/

lemma _root_.OAI.NumberTheory.Transcendence.DiffSh.isGE {X : Site} {B : RingSh X} {P : PrelogSh B}
    (D : DiffSh P) : D.cdga.cx.IsGE 0 :=
  fun x => CDGA.isGE_zero _ (D.stalk x).cdga_nonneg

variable (A : DiffSpace)

attribute [local irreducible] CxSh.sectionCx CxSh.god

lemma deRham_isGE : (deRham.data.obj A).IsGE 0 := A.diff.isGE

lemma derived_isGE : (derived.obj A).IsGE 0 :=
  (deRham_isGE A).Rsections

lemma sections_isGE : (sections.obj A).IsGE 0 :=
  (deRham_isGE A).sectionCx _

lemma derivedF_isGE (p : ℤ) : ((derivedF p).obj A).IsGE p :=
  (CxSh.cut.isGE (X := deRham.data.obj A) (n := p)).Rsections

lemma derivedF_isGE_zero (p : ℤ) : ((derivedF p).obj A).IsGE 0 :=
  (((deRham.data.obj A).cut p).isGE_cx (deRham_isGE A)).Rsections

lemma sectionsF_isGE (p : ℤ) : ((sectionsF p).obj A).IsGE p :=
  (CxSh.cut.isGE (X := deRham.data.obj A) (n := p)).sectionCx _

section

variable {X : Site} (B : CxSh X)

private lemma cut_inj (p i : ℤ) : Injective ((B.cut p).ι.rg.f i) :=
  (B.cut p).shortExact.rg.inj i

private lemma cut_bij (h : B.IsGE p) (i) : Bijective ((B.cut p).ι.rg.f i) :=
  (B.cut p).ι.test_onCochains (.id _) _ .bij i (fun x _ j _ => CxSh.cut.ι_bijective h x j)

attribute [local semireducible] CxSh.sectionCx

private lemma cutΓ_inj (p i : ℤ) : Injective ((B.cut p).ι.arrow.global.f i) :=
  (B.cut p).ι.onSection_injective _ i (fun x _ => (B.cut p).ι_injective x i)

private lemma cutΓ_bij {i} (h : p ≤ i) : Bijective ((B.cut p).ι.arrow.global.f i) :=
  (B.cut p).ι.onSection_bijective _ i (fun _ _ => Cx.cut.val_bijective h)

end

attribute [local irreducible] CxSh.Arrow.onSection CxSh.Hom.rg

lemma incF_injective (p i : ℤ) : Injective (((incF p).obj A).f i) :=
  cut_inj (deRham.data.obj A) p i

lemma incF_bijective (h : p ≤ 0) (i) : Bijective (((incF p).obj A).f i) :=
  cut_bij (deRham.data.obj A) (fun x j hj => deRham_isGE A x j (hj.trans_le h)) i

lemma incF_qiso (h : p ≤ 0) : ((incF p).obj A).Qiso :=
  Cx.Hom.qiso_of_bijective _ (incF_bijective A h)

lemma incΓF_injective (p i : ℤ) : Injective (((incΓF p).obj A).f i) :=
  cutΓ_inj (deRham.data.obj A) p i

lemma incΓF_bijective {i} (h : p ≤ i) : Bijective (((incΓF p).obj A).f i) :=
  cutΓ_bij (deRham.data.obj A) h

end OAI.NumberTheory.Transcendence.DiffSpace
