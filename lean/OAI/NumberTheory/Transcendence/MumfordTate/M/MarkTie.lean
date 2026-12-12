module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Op
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkCong

/-!
# Tie and series wrappers for (log) de Rham coefficients

`LogFam.Tied`: a congruence condition tying a log de Rham class to an
integral class at a center. Under hypotheses (centered, next
cohomology noetherian), in a polynomial basis this picks out a formal
vector (`LogFam.series`). Natural under pullback.

The results are applications of the general congruence lemmas for
coefficients; we provide an API here to match the chosen presentations
of cohomology groups and module structures exactly.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence
variable {J : Type*} [Category* J]
variable {S : Sites J} {T : Sites J} {U : Sites J} {V : Sites J}
variable {W : Cell J} {i : ℤ}

namespace CDGACoeffs
variable {A : CDGACoeffs S} {B : CDGACoeffs T}

abbrev unitMark (A : CDGACoeffs S) : A.cx.UnitMark :=
  (default : A.ConstMap ℤ).single

lemma Arrow.aligned (u : A.Arrow B) : u.cx.Aligned A.unitMark B.unitMark := by
  have h : (default : A.ConstMap ℤ).Maps default (.id _) u := Subsingleton.elim ..
  have e := h.single
  rw [show (RingHom.id ℤ).toAddMonoidHom = AddMonoidHom.id ℤ from rfl, Cx.single.map_id] at e
  exact e

variable {R R' : Type*} [CommRing R] [CommRing R']

abbrev tied (A : CDGACoeffs S) [A.cx.Scalar R] (g : U.Map S) (t : R)
    (z : U.hcellZ W i) (x : A.cx.hcell W i) : Prop :=
  MumfordTate.M.Tied g A.unitMark t z x

variable [A.cx.Scalar R] [B.cx.Scalar R'] {σ : R →+* R'}
variable {g : U.Map S} {k : V.Map T} {t : R} {z : U.hcellZ W i} {x : A.cx.hcell W i}

lemma tied_hunit (g : U.Map S) (t : R) (z : S.hcellZ W i) :
    A.tied g t (g.hcellZ W i z) (A.hunit W i z) :=
  MumfordTate.M.Tied.unit g _ t z

lemma tied.map (h : A.tied g t z x) (u : A.Arrow B) (a : V.Map U)
    (eqn : u.base.comp k = g.comp a) (lin : u.cx.Semilinear σ) :
    B.tied k (σ t) (a.hcellZ W i z) (u.cx.hcell W i x) :=
  MumfordTate.M.Tied.map h _ k a eqn u.aligned lin

lemma tied.specialize (h : A.tied g t z x) (u : A.Arrow B) (a : T.Map U)
    (eqn : u.base = g.comp a) (lin : u.cx.Semilinear σ) :
    SmulCong (σ t) (u.cx.hcell W i x) (B.hunit W i (a.hcellZ W i z)) :=
  MumfordTate.M.Tied.specialize h _ a eqn u.aligned lin

end CDGACoeffs

end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.LogFam

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg
open Polynomial
open Module (Basis)

variable {J : Type*} [Category* J] {W : Cell J} {i : ℤ}
variable {S T : LogSch} {U : Sites J} {V : Sites J}
variable {F : J ⥤ LogFam S} {G : J ⥤ LogFam T} {u : T ⟶ S}
variable {R R' : Type} [CommRing R] [CommRing R']
variable {g : U.Map (sites F)} {k : V.Map (sites G)}
variable {z : U.hcellZ W i} {x y : hcell F W i}

/-- Identification of the groups here with the groups for coefficients;
definitionally trivial, made explicit as a performance aid. -/
def hcoeff (F : J ⥤ LogFam S) (α : R →+* S.X.𝒪.Sections) (W : Cell J) (i : ℤ) :
    letI := drScalar F α
    letI := (constMap F α).scalar
    hcell F W i ≃ₗ[R] (forms F).cx.hcell W i :=
  letI := drScalar F α
  LinearEquiv.refl R (hcell F W i)

lemma hcoeff_hcell (α : R →+* S.X.𝒪.Sections) (β : R' →+* T.X.𝒪.Sections)
    (f : DMap G F u) (x : hcell F W i) :
    hcoeff G β W i (f.hcell W i x) =
      f.formsMap.arrow.cx.hcell W i (hcoeff F α W i x) := rfl

lemma hcoeff_hunit (F : J ⥤ LogFam S) (α : R →+* S.X.𝒪.Sections)
    (z : (sites F).hcellZ W i) :
    hcoeff F α W i (hunit F W i z) = (forms F).hunit W i z := rfl

lemma hcoeff_change (α : R →+* S.X.𝒪.Sections) (β : R' →+* S.X.𝒪.Sections)
    (x : hcell F W i) :
    hcoeff F α W i x = hcoeff F β W i x := rfl

attribute [local irreducible] DR hunit DMap.hcell

def Tied (F : J ⥤ LogFam S) (α : R →+* S.X.𝒪.Sections)
    (g : U.Map (sites F)) (t : R) (z : U.hcellZ W i) (x : hcell F W i) : Prop :=
  letI := (constMap F α).scalar
  (forms F).tied g t z (hcoeff F α W i x)

def Centered (F : J ⥤ LogFam S) (α : R →+* S.X.𝒪.Sections)
    (g : U.Map (sites F)) (t : R) (W : Cell J) : Prop :=
  letI := (constMap F α).scalar
  MumfordTate.M.Centered g (forms F).cx t W

abbrev HNoeth (F : J ⥤ LogFam S) (α : R →+* S.X.𝒪.Sections) (W : Cell J) (i : ℤ) :=
  letI := drScalar F α
  IsNoetherian R (hcell F W i)

abbrev HBasis (F : J ⥤ LogFam S) (α : R →+* S.X.𝒪.Sections)
    (W : Cell J) (i : ℤ) (ι : Type*) :=
  letI := drScalar F α
  Basis ι R (hcell F W i)

section
variable {α : R →+* S.X.𝒪.Sections} {β : R' →+* T.X.𝒪.Sections} {t : R}

lemma HNoeth.toCoeffs (h : HNoeth F α W i) :
    letI := (constMap F α).scalar
    IsNoetherian R ((forms F).cx.hcell W i) :=
  letI := (constMap F α).scalar
  letI := drScalar F α
  isNoetherian_of_surjective (hcoeff F α W _).toLinearMap
    (LinearMap.range_eq_top.mpr (hcoeff F α W _).surjective)

lemma hcoeff_congr (α : R →+* S.X.𝒪.Sections) :
    letI := drScalar F α
    letI := (constMap F α).scalar
    SmulCong t x y ↔ SmulCong t (hcoeff F α W i x) (hcoeff F α W i y) := by
  let := drScalar F α
  let := (constMap F α).scalar
  exact ⟨fun h => h.map (hcoeff F α W i).toLinearMap, fun h => by
    simpa using h.map (hcoeff F α W i).symm.toLinearMap⟩

lemma tied_hunit (F : J ⥤ LogFam S) (α : R →+* S.X.𝒪.Sections)
    (g : U.Map (sites F)) (t : R) (z : (sites F).hcellZ W i) :
    Tied F α g t (g.hcellZ W i z) (hunit F W i z) := by
  let := (constMap F α).scalar
  rw [Tied, hcoeff_hunit]
  exact CDGACoeffs.tied_hunit g t z

namespace Tied

lemma toCoeffs (h : Tied F α g t z x) :
    letI := (constMap F α).scalar
    (forms F).tied g t z (hcoeff F α W i x) := h

lemma of_dvd (h : Tied F α g t z x) {s : R} (d : s ∣ t) :
    Tied F α g s z x :=
  letI := (constMap F α).scalar
  MumfordTate.M.Tied.of_dvd h.toCoeffs d

lemma congr (h : Tied F α g t z x)
    (c : letI := drScalar F α; SmulCong t y x) :
    Tied F α g t z y :=
  letI := (constMap F α).scalar
  MumfordTate.M.Tied.congr h.toCoeffs ((hcoeff_congr α).mp c)

lemma map (h : Tied F α g t z x)
    (f : DMap G F u) (σ : R →+* R') (e : ∀ r, u.mapSec (α r) = β (σ r))
    (a : V.Map U) (eqn : f.sitesMap.comp k = g.comp a) :
    Tied G β k (σ t) (a.hcellZ W i z) (f.hcell W i x) := by
  let := (constMap F α).scalar
  let := (constMap G β).scalar
  rw [Tied, hcoeff_hcell α]
  exact CDGACoeffs.tied.map h.toCoeffs f.formsMap.arrow a eqn (f.maps σ e).semilinear

lemma specialize (h : Tied F α g t z x)
    (f : DMap G F u) (σ : R →+* R') (e : ∀ r, u.mapSec (α r) = β (σ r))
    (a : (sites G).Map U) (eqn : f.sitesMap = g.comp a) :
    letI := drScalar G β
    SmulCong (σ t) (f.hcell W i x) (hunit G W i (a.hcellZ W i z)) := by
  let := (constMap F α).scalar
  let := (constMap G β).scalar
  rw [hcoeff_congr β, hcoeff_hcell α, hcoeff_hunit]
  exact CDGACoeffs.tied.specialize h.toCoeffs f.formsMap.arrow a eqn (f.maps σ e).semilinear

end Tied

namespace Centered

lemma toCoeffs (h : Centered F α g t W) :
    letI := (constMap F α).scalar
    MumfordTate.M.Centered g (forms F).cx t W := h

lemma pow (h : Centered F α g t W) (n : ℕ) :
    Centered F α g (t ^ n) W :=
  letI := (constMap F α).scalar
  MumfordTate.M.Centered.pow h.toCoeffs n

lemma reflects (h : Centered F α g t W)
    (hx : Tied F α g t z x) (hy : Tied F α g t z y) :
    letI := drScalar F α
    SmulCong t x y :=
  letI := (constMap F α).scalar
  (hcoeff_congr α).mpr (MumfordTate.M.Centered.reflects h.toCoeffs hx.toCoeffs hy.toCoeffs)

lemma lifts (h : Centered F α g t W) (z : U.hcellZ W i) (hn : HNoeth F α W (i+1)) :
    ∃ x, Tied F α g t z x := by
  let := (constMap F α).scalar
  let := drScalar F α
  have := hn.toCoeffs
  obtain ⟨b, hb⟩ := MumfordTate.M.Centered.lifts h.toCoeffs (forms F).unitMark z
  obtain ⟨x, rfl⟩ := (hcoeff F α W i).surjective b
  exact ⟨x, hb⟩

end Centered
end

variable {ι : Type*}
variable {α : R[X] →+* S.X.𝒪.Sections} {β : R'[X] →+* T.X.𝒪.Sections}

/-- The series vector in a polynomial basis. -/
def series (F : J ⥤ LogFam S) (α : R[X] →+* S.X.𝒪.Sections)
    (g : U.Map (sites F)) (z : U.hcellZ W i)
    (b : HBasis F α W i ι) : ι → PowerSeries R :=
  letI := (constMap F α).scalar
  letI := drScalar F α
  MumfordTate.M.Tied.series g (forms F).unitMark z (b.map (hcoeff F α W i))

lemma coeff_series
    (hc : Centered F α g Polynomial.X W) (hn : HNoeth F α W (i+1))
    (b : HBasis F α W i ι) {j n : ℕ} (hx : Tied F α g (Polynomial.X ^ n) z x)
    (s : ι) (hj : j < n) :
    letI := drScalar F α
    PowerSeries.coeff j (series F α g z b s) = (b.repr x s).coeff j := by
  let := (constMap F α).scalar
  let := drScalar F α
  have := hn.toCoeffs
  rw [series, MumfordTate.M.Tied.coeff_series _ _ _ _ hc.toCoeffs hx.toCoeffs s hj]
  simp

variable [Fintype ι]
open MumfordTate.M.PolynomialFrame

lemma jet_series
    (hc : Centered F α g Polynomial.X W) (hn : HNoeth F α W (i+1))
    (z : U.hcellZ W i) (b : HBasis F α W i ι) (n : ℕ) :
    letI := drScalar F α
    Tied F α g (Polynomial.X ^ n) z (jet b (series F α g z b) n) := by
  let := drScalar F α
  obtain ⟨x, hx⟩ := (hc.pow n).lifts z hn
  apply hx.congr
  exact congr_of_coeff b fun s _ hj =>
    (coeff_jet _ _ _ hj).trans (coeff_series hc hn b hx s hj)

theorem series_map
    (hc : Centered F α g Polynomial.X W) (hn : HNoeth F α W (i+1))
    (hc' : Centered G β k Polynomial.X W) (hn' : HNoeth G β W (i+1))
    {z' : V.hcellZ W i} {b : HBasis F α W i ι} {c : HBasis G β W i ι}
    (f : DMap G F u) (σ : R →+* R')
    (e : ∀ r, u.mapSec (α r) = β (mapRingHom σ r))
    (a : V.Map U) (eqn : f.sitesMap.comp k = g.comp a)
    (hz : a.hcellZ W i z = z') (hb : ∀ s, f.hcell W i (b s) = c s) (s : ι) :
    series G β k z' c s = PowerSeries.map σ (series F α g z b s) := by
  let := (constMap F α).scalar
  let := drScalar F α
  let := (constMap G β).scalar
  let := drScalar G β
  have := hn.toCoeffs
  have := hn'.toCoeffs
  unfold series
  refine MumfordTate.M.Tied.series_map hc.toCoeffs hc'.toCoeffs f.formsMap.arrow.cx a σ
    eqn f.formsMap.arrow.aligned (f.maps _ e).semilinear hz ?_ s
  intro t
  rw [Basis.map_apply, Basis.map_apply, ← hcoeff_hcell α β, hb]

end OAI.NumberTheory.Transcendence.LogFam
