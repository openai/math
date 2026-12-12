module

public import OAI.NumberTheory.Transcendence.Geo.QC.CompareResolution
public import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Acyclicity via finite resolutions

On an open where `𝒪` is acyclic, if a sheaf is modeled on a module of
finite projective dimension, with the ring extension flat at each stalk,
then acyclicity transfers (under finiteness hypotheses). Consequently
over smooth affines and for coherent coefficients, acyclicity for
analytic functions suffices to give that for coefficients.

We work first with a global open and constant sheaves, using exactness
of flat pullback, then slice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC.PD
open ModSh

variable {T : Site.{0}} {A : Type} [CommRing A] {R : RingSh.{0,0} T}

abbrev sheaf (T : Site.{0}) (A D : Type) [CommRing A] [AddCommGroup D] [Module A D] :
    ModSh (RingSh.const T A) :=
  ModSh.const T A D


variable {D E : Type} [AddCommGroup D] [Module A D] [AddCommGroup E] [Module A E]

def map (f : D →ₗ[A] E) : (sheaf T A D).Hom (sheaf T A E) where
  stalk _ := f
  good := Sheets.map_const T f

variable (φ : RingSh.Map (Geom.id T) (RingSh.const T A) R)

def mapFree (n : ℕ) :
    Map φ (sheaf T A (Fin n → A)) (pi (fun _ : Fin n => R.self)) :=
  Map.pi (fun j => φ.toMod.precomp (map (A := A) (D := Fin n → A) (E := A) (LinearMap.proj j)))

lemma mapFree_bc (n : ℕ) : (mapFree φ n).IsBC := by
  intro y
  let f : A →+* R.stalk y := φ y
  change IsBC f (fun x : Fin n → A => fun j => f (x j))
  exact IsBC.pi (fun _ : Fin n => IsBC.ringHom f)

variable {φ} {M : ModSh.{0,0,0} R} {u : Map φ (sheaf T A D) M}

lemma acyclic_projective (hu : u.IsBC) (ac : R.self.Acyclic)
    [Module.Finite A D] [Module.Projective A D] : M.Acyclic := by
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin' A D
  obtain ⟨s,e⟩ := Module.projective_lifting_property g LinearMap.id hg
  let a := hu.baseChange (mapFree φ n) (map s)
  let b := (mapFree_bc φ n).baseChange u (map g)
  have ba : b.comp a = Hom.id M := by
    rw [← hu.baseChange_comp]
    have : (map (T := T) g).comp (map s) = Hom.id _ := by
      ext p x; exact DFunLike.congr_fun e x
    rw [this, hu.baseChange_id]
  intro i hi
  have := acyclic_pi (fun _ : Fin n => R.self) (fun _ => ac) i hi
  have e := Hom.comp_H b a i
  rw [ba, Hom.id_H] at e
  exact (show LeftInverse (b.H i) (a.H i) from DFunLike.congr_fun e.symm).injective.subsingleton

lemma acyclic [IsNoetherianRing A]
    (fl : ∀ y, (φ y).Flat) (ac : R.self.Acyclic) (hu : u.IsBC)
    [Module.Finite A D] (n : ℕ) (hpd : Module.PdLE A D n) : M.Acyclic := by
  induction n generalizing D M with
  | zero =>
    have := Module.pdLE_zero.mp hpd
    exact acyclic_projective hu ac
  | succ n ih =>
    obtain ⟨k,g,hg⟩ := Module.Finite.exists_fin' A D
    have pd := (Module.pdLE_ker g hg n).mp hpd
    have hk := φ.isBC_unitMod (sheaf T A (LinearMap.ker g))
    have e : ShortExact (map (LinearMap.ker g).subtype) (map (T := T) g) :=
      ⟨fun _ => Subtype.val_injective, fun _ => g.exact_subtype_ker_map, fun _ => hg⟩
    exact (e.baseChange fl hk (mapFree_bc φ k) hu).acyclic_right
      (ih hk pd) (acyclic_pi _ (fun _ => ac))

end QC.PD


namespace ModSh

variable {X : Type} [TopologicalSpace X] {U : Opens X}
  {R : RingSh.{0,0} (TopSite X)}

lemma acyclicOn_iff_onSet (M : ModSh R) (U : Opens X) :
    M.AcyclicOn ((TopSite X).yon U) ↔ (M.onSet U).Acyclic :=
  (Map.pull (TopSite.subtype _) M).acyclicOn_iff_open
    U.isOpen.isOpenEmbedding_subtypeVal Subtype.range_val (fun _ => bijective_id)

lemma Models.acyclicOn
    {A D : Type} [CommRing A] [IsNoetherianRing A]
    [AddCommGroup D] [Module A D] [Module.Finite A D]
    {σ : A →+* R.Sec U} {M : ModSh.{0,0,0} R} {f : D →ₛₗ[σ] M.Sec U}
    (h : M.Models U σ f)
    (fl : ∀ x hx, ((R.germ U x hx).comp σ).Flat)
    (pd : ∃ n, Module.PdLE A D n)
    (ac : R.self.AcyclicOn ((TopSite X).yon U)) :
    M.AcyclicOn ((TopSite X).yon U) := by
  rw [acyclicOn_iff_onSet] at ac ⊢
  let φ : RingSh.Map (Geom.id _) (RingSh.const _ A) (R.onSet U) := {
    stalk x := (R.germ U x ⟨x.property⟩).comp σ
    good := by
      rw [Geom.pull_id]
      exact Sheets.map_from_const fun a => (R.secEquivOnSet U (σ a)).isGlobal }

  let u : Map φ (QC.PD.sheaf _ A D) (M.onSet U) := {
    stalk x :=
      letI : RingHomCompTriple σ (R.germ U x ⟨x.property⟩) (φ x) := ⟨rfl⟩
      (M.germ U x ⟨x.property⟩).comp f
    good := by
      rw [Geom.pull_id]
      exact Sheets.map_from_const fun d => (M.secEquivOnSet U (f d)).isGlobal }
  obtain ⟨n,pd⟩ := pd
  exact QC.PD.acyclic (u := u) (fun x => fl x ⟨x.property⟩) ac (fun x => h.bc x ⟨x.property⟩) n pd

open CategoryTheory AlgebraicGeometry

variable {Y : Scheme.{0}} {V : Y.Opens}

lemma _root_.AlgebraicGeometry.Scheme.Hom.smooth_spSec {A : Type} [CommRing A]
    (π : Y ⟶ Sp A) [Smooth π] (hV : IsAffineOpen V) :
    (π.spSec V).Smooth := by
  have e : π.spSec V = (Y.secEquiv V).toRingHom.comp
      ((π.appLE ⊤ V le_top).hom.comp Sp.global.toRingHom) :=
    RingHom.ext (π.spSec_eq V)
  rw [e]
  exact ((RingHom.Smooth.of_bijective Sp.global.bijective).comp
    (π.smooth_appLE (isAffineOpen_top _) hV _)).comp
    (.of_bijective (Y.secEquiv V).bijective)

theorem Map.IsBC.acyclicOn
    {k : Type} [Field k] (π : Y ⟶ Sp k) [Smooth π]
    {f : C(X, Y)} {φ : RingSh.Map (TopSite.map f) Y.𝒪 R}
    {M : ModSh.{0,0,0} Y.𝒪} {N : ModSh.{0,0,0} R} {u : Map φ M N}
    (h : u.IsBC) (flat : ∀ x, (φ x).Flat) (hm : M.FP)
    (hV : IsAffineOpen V) (e : U ≤ V.comap f)
    (ac : R.self.AcyclicOn ((TopSite X).yon U)) :
    N.AcyclicOn ((TopSite X).yon U) := by
  let := (π.spSec V).toAlgebra
  have := (π.smooth_spSec hV).toAlgebra
  have := Algebra.FiniteType.isNoetherianRing k (Y.𝒪.Sec V)
  have := hm.finite_sec hV

  obtain ⟨n, hn⟩ := Module.exists_pdLE_of_smooth.{0,0} k (Y.𝒪.Sec V)
  exact (((hm.qc.secModels hV).map_iff u e).mpr (fun x _ => h x)).acyclicOn
    (fun x hx => (hV.affineData.germ_flat (f x) ⟨e hx.down⟩).comp (flat x))
    ⟨n, hn _⟩ ac

end ModSh

namespace QC.Plane

open CategoryTheory AlgebraicGeometry ModSh

variable {X A B ι : Type} [TopologicalSpace X] [CommRing A] [CommRing B] [Fintype ι]
  {R : RingSh.{0,0} (TopSite X)} {f : C(X, space A ι)}
  {φ : RingSh.Map (TopSite.map f) (space A ι).𝒪 R}
  {σ : A →+* B} {β : B →+* R.Sections}
  {V : ι → Opens X}
  {k : Type} [Field k]

lemma good_pull (p : space A ι ⟶ Sp k) [Smooth p] (flat : ∀ x, (φ x).Flat)
    (ac : Cech.Good V R.self.ab) (hv : Cech.Over (U A) V (TopSite.map f))
    {M : ModSh.{0,0,0} (space A ι).𝒪} {N : ModSh.{0,0,0} R} {u : Map φ M N}
    (hu : u.IsBC) (hm : M.FP) :
    Cech.Good V N.ab :=
  ⟨ac.cover, fun s hs => hu.acyclicOn p flat hm (affine_inter A s hs) (hv.inter s) (ac.acyclic s hs)⟩


attribute [local instance] scalar

/-- A compatible Laurent cover on the target. -/
def Matching (φ : RingSh.Map (TopSite.map f) (space A ι).𝒪 R)
    (β : B →+* R.Sections)
    (hv : Cech.Over (U A) V (TopSite.map f)) [Nonempty ι] (d : ℤ) : Prop :=
  ∃ (N : ModSh.{0,0,0} R) (u : Map φ (twistModule A ι d) N),
    u.IsBC ∧
    letI := N.scalar β
    ∃ M : LaurentCover V N.ab B d,
      ∀ e, Cech.secMap u.arrow hv Finset.univ ((cover A ι d).mono e) = M.mono e

theorem comparison [IsNoetherianRing A]
    (p : space A ι ⟶ Sp k) [Smooth p] (flat : ∀ x, (φ x).Flat)
    (fl : σ.Flat) (over : φ.LiesOver σ (planeSections A ι) β)
    (ac : Cech.Good V R.self.ab) (hv : Cech.Over (U A) V (TopSite.map f))
    (match_all : ∀ [Nonempty ι] (d : ℤ), Matching φ β hv d) :
    FlatComparison.{0,0} σ φ (planeSections A ι) β ModSh.FP := by
  cases isEmpty_or_nonempty ι
  · refine ⟨fl, over, ?_⟩
    intro M N u hm hu i
    let := M.scalar (planeSections A ι)
    let := N.scalar β
    rcases lt_or_ge i 0 with hi|hi
    · have := M.H_neg hi
      have := N.H_neg hi
      exact IsBC.of_subsingleton _ _

    · have ei : Nat.card ι ≤ i := by simpa
      have := (good_qc hm.qc).vanish i ei
      have := (good_pull p flat ac hv hu hm).vanish i ei
      exact IsBC.of_subsingleton _ _
  have := locally_noetherian A ι
  refine comparison_of_ample over fl flat (ample A ι) (fun d => ?_)
    (Nat.card ι) (fun _ _ _ hm hu i hi => ⟨(good_qc hm.qc).vanish _ hi,
      (good_pull p flat ac hv hu hm).vanish _ hi⟩)
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨N,u,hu,M,hM⟩ := match_all d
  let := N.scalar β
  exact ⟨N,u,hu,(cover A ι d).compare M u.arrow (u.semilinear_arrow over) hv hM⟩

end QC.Plane
end OAI.NumberTheory.Transcendence
