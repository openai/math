module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.GrAction
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Pin
public import OAI.NumberTheory.Transcendence.Geo.QC.Affine
public import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC

/-!
# Base change from a point

Calculating a module on an affine via a map out of a module on a point.
We use this both for quasi-coherence, and for the affine U comparison
after rationalization.
-/

@[expose] public section
noncomputable section

open Function AlgebraicGeometry
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B] (σ : A →+* B)

lemma isBC_of_both_subsingleton {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module B N] [Subsingleton M] [Subsingleton N] (f : M → N) :
    IsBC σ f := by
  refine IsBC.of_lift_unique (σ := σ) ⟨⟨f, fun _ _ => Subsingleton.elim ..⟩,
    fun _ _ => Subsingleton.elim ..⟩ ?_
  intro P _ _ g
  refine ⟨0, fun x => ?_, fun _ _ => Subsingleton.elim ..⟩
  rw [Subsingleton.elim x 0, map_zero g]; rfl

lemma AbSh.arrow_acyclicBC {S T : Site} {F : AbSh S} {G : AbSh T}
    [F.Scalar A] [G.Scalar B] (a : F.Arrow G)
    (hf : F.Acyclic) (hg : G.Acyclic)
    (h : IsBC σ (a.onSection (.unit _ (Sh.const T Unit)))) (i : ℤ) :
    IsBC σ (a.H i) := by
  by_cases hi : i = 0
  · subst i
    exact (IsBC.iff_equiv_square
      { F.sectionEquiv 0 with map_smul' := F.sectionEquiv_smul 0 }
      { G.sectionEquiv 0 with map_smul' := G.sectionEquiv_smul 0 }
      (fun s => (a.sectionEquiv 0 s).symm)).mp h
  · have : Subsingleton (F.H i) := hf.subsingleton hi
    have : Subsingleton (G.H i) := hg.subsingleton hi
    exact isBC_of_both_subsingleton σ _

namespace Pin

lemma acyclic (F : AbSh site) : F.Acyclic := by
  intro i hi
  have : Subsingleton (((F.single 0).stalk pt).E i) := Cx.single.subsingleton hi.ne'
  exact (fill_into_qiso (F.single 0) ⟨0, fun _ _ h => Cx.single.subsingleton h.ne⟩ i).2.subsingleton

def extend {D : site.pt → Type*} (a : Sheets D) (x : D pt) : a.Sections :=
  a.mkGlobal (fun _ => x) (by
    obtain ⟨s, rfl⟩ := (center.bijective a).2 x
    exact s.isGlobal)

@[implicit_reducible]
def toSections (F : AbSh site) (A : Type) [CommRing A] [F.Scalar A] :
    F.stalk pt ≃ₗ[A] F.Sections where
  toFun := extend F.sheets
  invFun s := s pt ()
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {P : RingSh.{0, 0} site}

def includeSec (P : RingSh site) : P pt →+* P.Sections where
  toFun := extend P.sheets
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable {X : Scheme.{0}} {f : Geom (TopSite X) site}
variable (φ : RingSh.Map f P X.𝒪)

def overSec : P pt →+* X.𝒪.Sections :=
  φ.sections.comp (includeSec P)

def over : P pt →+* X.𝒪.Sec ⊤ :=
  (X.𝒪.toSec ⊤).comp (overSec φ)

lemma over_stalk (x : X) :
    (X.𝒪.germ ⊤ x ⟨trivial⟩).comp (over φ) = φ x := rfl

variable {F : AbSh site} {G : AbSh (TopSite X)}
    {m : F.Action P} {n : G.Action X.𝒪}
    (u : (f.pullAb F).Hom G) (h : m.IsPull n φ u)

/-- Map out of the point-stalk to sections on `⊤`. -/
def gen : m.modSh pt →ₛₗ[over φ] n.modSh.Sec ⊤ where
  toFun x :=
    let s := h.isMap.map.sections (extend F.sheets x)
    G.sheets.mkSec _ (s.isGlobal _)
  map_add' _ _ := by ext x hx; exact map_add (u.app x) _ _
  map_smul' _ _ := by ext x hx; exact h.isMap x _ _

lemma models : n.modSh.Models ⊤ (over φ) (gen φ u h) :=
  ⟨fun x _ => h x⟩

include h in
lemma qc : n.modSh.QC :=
  fun _ => (models φ u h).qcAt trivial

variable (α : A →+* P.Sections) (β : B →+* X.𝒪.Sections)

def Pushes : Prop :=
  IsPushout (CommRingCat.ofHom σ) (CommRingCat.ofHom ((P.evalSections pt).comp α))
    (CommRingCat.ofHom ((X.𝒪.toSec ⊤).comp β)) (CommRingCat.ofHom (over φ))

lemma bc [IsAffine X] (a : F.Arrow G)
    (φ : RingSh.Map a.base P X.𝒪)
    (po : Pushes σ φ α β)
    (h : m.IsPull n φ a.hom) :
    letI := m.scalar α
    letI := n.scalar β
    ∀ i, IsBC σ (a.H i) := by
  let := m.scalar α
  let := n.scalar β
  have q := qc φ a.hom h
  refine AbSh.arrow_acyclicBC σ a (acyclic F) q.acyclic ?_
  have b : IsBC σ (show F.stalk pt → G.Sec ⊤ from gen φ a.hom h) :=
    IsBC.restrict_pushout ((models φ a.hom h).isBC (isAffineOpen_top X).affineData) po
  exact (IsBC.iff_equiv_square (toSections F A) (QC.MV.all B G).symm (fun _ => rfl)).mp b

lemma bc' [IsAffine X] [F.Scalar A] [G.Scalar B] (hm : m.Compat α) (hn : n.Compat β)
    (a : F.Arrow G)
    (φ : RingSh.Map a.base P X.𝒪)
    (po : Pushes σ φ α β)
    (h : m.IsPull n φ a.hom) :
    ∀ i, IsBC σ (a.H i) := by
  rw [hm.eq, hn.eq]
  exact bc σ α β a φ po h

abbrev LocAt (M : Submonoid A) : Prop :=
  letI := σ.toAlgebra
  IsLocalization M B

abbrev Loc : Prop := ∃ M, LocAt σ M

section
variable {C : Type} [CommRing C] {σ}

lemma LocAt.post {M : Submonoid A} (h : LocAt σ M) (g : B →+* C) (hg : Bijective g) :
    LocAt (g.comp σ) M :=
  letI := σ.toAlgebra
  (IsLocalization.isLocalization_iff_of_ringEquiv M (RingEquiv.ofBijective g hg)).mp h

lemma Loc.of_bijective (h : Bijective σ) : Loc σ :=
  ⟨IsUnit.submonoid A, LocAt.post (σ := algebraMap A A) (by
    change IsLocalization (IsUnit.submonoid A : Submonoid A) A
    infer_instance) σ h⟩

lemma Loc.comp {g : B →+* C} (hg : Loc g) (h : Loc σ) :
    Loc (g.comp σ) := by
  obtain ⟨M, h⟩ := h
  obtain ⟨N, hg⟩ := hg
  let := σ.toAlgebra
  let := g.toAlgebra
  let := (g.comp σ).toAlgebra
  let : IsLocalization M B := h
  let : IsLocalization N C := hg
  let : IsScalarTower A B C := .of_algebraMap_eq (fun _ => rfl)
  exact ⟨_, IsLocalization.localization_localization_isLocalization M N C⟩

lemma Loc.et (h : Loc σ) : σ.FormallyEtale := by
  obtain ⟨M, h⟩ := h
  let := σ.toAlgebra
  let : IsLocalization M B := h
  exact Algebra.FormallyEtale.of_isLocalization M

lemma Loc.flat (h : Loc σ) : σ.Flat := by
  obtain ⟨M, h⟩ := h
  let := σ.toAlgebra
  let : IsLocalization M B := h
  exact IsLocalization.flat B M

end

lemma sec_all : Bijective (X.𝒪.toSec ⊤) := by
  let := X.𝒪.self.scalar (.id _)
  exact (QC.MV.all X.𝒪.Sections X.𝒪.self.ab).bijective

lemma loc_stalk [IsAffine X] (lo : Loc (overSec φ)) (x : X) :
    Loc (φ x) := by
  have l' := (Loc.of_bijective sec_all).comp lo
  rw [← over_stalk]
  exact Loc.comp ⟨_, (isAffineOpen_top X).affineData.loc ⟨x, trivial⟩⟩ l'

lemma pushes_of_loc
    (h : φ.LiesOver σ α β) (M : Submonoid A) (hl : LocAt σ M)
    (ho : LocAt (overSec φ) (M.map ((P.evalSections pt).comp α))) :
    Pushes σ φ α β := by
  let C := X.𝒪.Sec ⊤
  let α' := (P.evalSections pt).comp α
  let β' := (X.𝒪.toSec ⊤).comp β
  let := σ.toAlgebra
  let := α'.toAlgebra
  let := β'.toAlgebra
  let := (over φ).toAlgebra
  let := (β'.comp σ).toAlgebra
  let : IsLocalization M B := hl
  let : IsLocalization (Algebra.algebraMapSubmonoid (P pt) M) C :=
    ho.post _ sec_all
  have : IsScalarTower A B C := .of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A (P pt) C := .of_algebraMap_eq
    (fun a => congrArg (X.𝒪.toSec ⊤) (h.sections a).symm)
  exact CommRingCat.isPushout_iff_isPushout.mpr
    (Algebra.isPushout_of_isLocalization M B (P pt) C).symm

end Pin

namespace PLRingSh.Chart

open Pin

variable {P : PLRingSh.{0, 0, 0} site}
variable {X : LogSch} [AlgebraicGeometry.IsAffine X.X] {f : Geom (TopSite X.X) site}
variable (c : Chart (Prelog.units A).bundle P)
    (d : LogSch.Chart (Prelog.units B).bundle X)
    (L : ℕ) (p : P.Map X.PL f)
    (h : c.post p = d.pre (Prelog.unitsMap σ).bundle)
variable [Tray.U.GrLocality.{0, 0, 0, 0, 0}]

attribute [local instance] uScalar uStable uGrScalar
attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.sectionCx

lemma pin_hbc (M : Submonoid A) (hl : LocAt σ M)
    (ho : LocAt (overSec (X := X.X) p.ring) (M.map (c.stalk pt).ring))
    (st : p.log.IsStrict) :
    (c.uMap d L σ p h).cdga.cx.rg.HBC σ ∧
      ∀ i, ((c.uMap d L σ p h).fil i).rg.HBC σ := by
  have l : Loc σ := ⟨M, hl⟩
  refine c.u_hbc d L σ p h l.flat fun i n =>
    Pin.bc' (X := X.X) σ _ _ (c.uGrHomology_compat L i n) (d.uGrHomology_compat L i n)
      (((c.uMap d L σ p h).gr i).H n) p.ring
      (pushes_of_loc _ _ _ _ (c.liesOver d σ p h) M hl ho)
      (c.u_isPull d L σ p h l.et (loc_stalk _ ⟨_, ho⟩) st i n)

end PLRingSh.Chart
end OAI.NumberTheory.Transcendence
