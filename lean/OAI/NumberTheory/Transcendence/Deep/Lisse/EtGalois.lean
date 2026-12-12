module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.Affine
public import OAI.NumberTheory.Transcendence.Deep.Et.Map
import OAI.NumberTheory.Transcendence.Deep.Et.EtO
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Étale Galois theory

Combining the abstract Galois theory of finite local systems with
their representability by finite étale covers on an affine scheme.
We also show a criterion for a finite étale algebra over the generic
fiber to extend to the base. As an application treated here, transport of
roots of units. Others (§§F,B,T): realizing packets with idempotent
markers on the measurement curve.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry TensorProduct
open OverPoint

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

namespace EtSite

abbrev spMap (σ : R →+* S) := map (Sp.map σ)

variable {σ : R →+* S} [Algebra R A]

/-- The fiber of a section. -/
def ev (x : (Sp S).GeomPt) (s : Sol σ A) : Sol (spMap σ x).rv A :=
  (s.map x.rv).ofEq (x.rv_push σ).symm

@[simp] theorem ev_apply (x : (Sp S).GeomPt) (s : Sol σ A) (a) :
    ev x s a = x.rv (s a) := rfl

attribute [local instance] sp_etale

theorem triangle (s : Sol σ A) :
    Sp.map s.toRingHom ≫ Sp.map (algebraMap R A) = Sp.map σ := by
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext s.commutes)

theorem of_triangle (g : Sp S ⟶ Sp A)
    (h : g ≫ Sp.map (algebraMap R A) = Sp.map σ) :
    ∃ s : Sol σ A, Sp.map s.toRingHom = g := by
  have e : (Sp.pre g).comp (algebraMap R A) = σ := by
    apply Function.LeftInverse.injective Sp.pre_map
    rw [Sp.map_comp, Sp.map_pre, h]
  have := DFunLike.congr_fun e
  exact ⟨⟨Sp.pre g, this⟩, Sp.map_pre g⟩

theorem hom_ev (x : (Sp S).GeomPt) (s : Sol σ A) :
    ((spMap σ x).liftSol.symm (ev x s)).hom = x.hom ≫ Sp.map s.toRingHom := by
  change Sp.map (x.rv.comp s.toRingHom) = _
  rw [Sp.map_comp, map_rv]

variable [Algebra.Etale R A]

theorem ev_ext (s t : Sol σ A) (h : ∀ x, ev x s = ev x t) : s = t := by
  have hh : Sp.map s.toRingHom = Sp.map t.toRingHom := by
    refine OverPoint.hom_ext _ ((triangle s).trans (triangle t).symm) ?_
    intro x
    rw [push_eq_iff, ← hom_ev, ← hom_ev, h]
  have he := DFunLike.congr_fun (Function.LeftInverse.injective Sp.pre_map hh)
  exact Sol.ext he

theorem global_ev (s : Sol σ A) :
    ((spMap σ).pullSheets (sol R A)).Global (fun x => ev x s) := by
  have hu : ((spMap σ).over (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (ev x s)) :=
    (over_global_iff _).mpr ⟨_, triangle s, fun x => hom_ev x s⟩
  intro U
  exact ((spMap σ).pull_good (hu U) affGood_sol).congr fun x _ => Equiv.apply_symm_apply ..

theorem of_global {u : ∀ x, Sol (spMap σ x).rv A}
    (h : ((spMap σ).pullSheets (sol R A)).Global u) :
    ∃ s : Sol σ A, ∀ x, ev x s = u x := by
  have hu : ((spMap σ).over (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (u x)) := by
    rw [← Geom.pull_chart]
    exact ((spMap σ).pull_map (Sheets.map_reindex_symm ..)).global h
  obtain ⟨g, hg, eq⟩ := (over_global_iff _).mp hu
  obtain ⟨s, rfl⟩ := of_triangle g hg
  exact ⟨s, fun x => (spMap σ x).liftSol.symm.injective (Lift.ext
    ((hom_ev x s).trans (eq x).symm))⟩

variable [Algebra R B]

/-- Generic section. -/
def self (R B : Type) [CommRing R] [CommRing B] [Algebra R B] : Sol (algebraMap R B) B :=
  ⟨RingHom.id _, fun _ => rfl⟩

@[elab_as_elim]
theorem sol_induction {motive : ∀ x : (Sp R).GeomPt, Sol x.rv B → Prop}
    (taut : ∀ y, motive _ (ev y (self R B))) (x : (Sp R).GeomPt) (u : Sol x.rv B) :
    motive x u := by
  obtain ⟨u, rfl⟩ := x.liftSol.surjective u
  induction x, u using Lift.induction with
  | taut y => exact taut y

theorem hom_ext (f g : A →ₐ[R] B)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv B), u.comp f = u.comp g) : f = g :=
  Sol.equivAlgHom.symm.injective (ev_ext _ _ fun y => h _ (ev y (self R B)))

theorem of_map [Algebra.Etale R B] {f : ∀ x : (Sp R).GeomPt, Sol x.rv B → Sol x.rv A}
    (h : (sol R B).Map (sol R A) f) :
    ∃ g : A →ₐ[R] B, ∀ x u, u.comp g = f x u := by
  obtain ⟨s, hs⟩ := of_global
    (((spMap _).pull_map h).global (global_ev (self R B)))
  exact ⟨Sol.equivAlgHom s, sol_induction hs⟩

omit [Algebra.Etale R A] in
def evalSelf (x : (Sp R).GeomPt) : Sol x.rv R := ⟨x.rv, fun _ => rfl⟩

theorem global_evalSelf : (sol R R).Global evalSelf := by
  -- Only one possible section
  have hu (x : (Sp R).GeomPt) (u : Sol x.rv R) : u = evalSelf x := Sol.ext u.commutes
  intro U
  refine (sol R R).locality fun x t => ?_
  obtain ⟨_, _, _, e, s, hs, -⟩ := (sol R R).exists_good_over t (evalSelf x)
  exact ⟨_, _, _, e, hs.congr (fun y _ => hu y _)⟩

theorem global_sol {s : ∀ x : (Sp R).GeomPt, Sol x.rv A} :
    (sol R A).Global s ↔ ∃ f : A →ₐ[R] R, ∀ x, (evalSelf x).comp f = s x := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := of_map (B := R) (f := fun x _ => s x) fun _ _ _ => h _
    exact ⟨f, fun x => hf x _⟩
  · rintro ⟨f, hf⟩
    rw [← funext hf]
    exact (map_sol_comp f).global global_evalSelf

end EtSite

namespace EtSite

variable [Algebra R A]

/-- A square with A → B, over σ : R → S, pulls back affine solutions. -/
def res [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) : Sol (spMap σ x).rv A :=
  (f.map u.toRingHom).ofEq (Eq.trans
    (RingHom.ext fun r => u.commutes (σ r)) (x.rv_push σ).symm)

@[simp]
theorem res_apply [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) (a) :
    res f x u a = u (f a) := rfl

theorem map_res [Algebra.Etale R A] [Algebra S B] [Algebra.Etale S B]
    {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A) :
    (sol S B).Map ((spMap σ).pullSheets (sol R A)) (res f) := by
  have w : CommSq (Sp.map f.toRingHom) (affine S B).hom (affine R A).hom (Sp.map σ) :=
    ⟨(triangle f).trans (Sp.map_comp ..)⟩
  rw [map_sol_iff]
  refine ((spMap σ).pull_good (OverSite.square_good w) affGood_sol).congr fun x t => ?_
  have := DFunLike.congr_fun (t.up.rv_push f.toRingHom)
  exact Sol.ext this

variable [Algebra R S]

def tensor (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra R S]
    (x : (Sp S).GeomPt) :
    Sol x.rv (S ⊗[R] A) ≃ Sol (spMap (algebraMap R S) x).rv A :=
  Sol.tensorEquiv.trans (solCast (x.rv_push _).symm)

@[simp] theorem tensor_apply (x : (Sp S).GeomPt) (u : Sol x.rv (S ⊗[R] A)) (a : A) :
    tensor R A x u a = u (1 ⊗ₜ a) := rfl

theorem map_tensor [Algebra.Etale R A] :
    (sol S (S ⊗[R] A)).Map ((spMap (algebraMap R S)).pullSheets (sol R A))
      (fun x => tensor R A x) := by
  let f : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  exact map_res ((Sol.equivAlgHom.symm f).ofEq (IsScalarTower.algebraMap_eq R S _))

end EtSite

namespace Geom
variable {S T : Site}

def sendLoop (f : Geom S T) (x : S.pt) : S.FPath x x →* T.FPath (f x) (f x) where
  toFun := f.sendPath
  map_one' := f.sendPath_refl x
  map_mul' _ _ := f.sendPath_trans _ _

theorem continuous_sendLoop (f : Geom S T) (x : S.pt) : Continuous (f.sendLoop x) :=
  f.continuous_sendPath

end Geom

abbrev EtPath {X : Scheme.{0}} (x y : X.GeomPt) := (EtSite X).FPath x y

namespace Site.FPath

open EtSite

variable [ConnectedSpace (PrimeSpectrum R)]
variable {x y z : (EtSite (Sp R)).pt} {u v : (EtSite (Sp S)).pt} {σ : R →+* S}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]

/-- Monodromy on geometric solutions. -/
def trSol (g : EtPath x y) : Sol x.rv A ≃ Sol y.rv A :=
  g.tr lisse_sol

theorem locallyConstant_trSol :
    IsLocallyConstant (fun g : EtPath x y => g.trSol (A := A)) :=
  locallyConstant_tr lisse_sol

@[simp] theorem trSol_refl : (.refl x : EtPath x x).trSol (A := A) = .refl _ :=
  tr_refl _ lisse_sol

@[simp]
theorem trSol_trans (g : EtPath x y) (k : EtPath y z) :
    (g.trans k).trSol (A := A) = g.trSol.trans k.trSol :=
  tr_trans _ _ lisse_sol

@[simp] theorem trSol_symm (g : EtPath x y) :
    g.symm.trSol (A := A) = g.trSol.symm :=
  tr_symm _ lisse_sol

theorem trSol_ev (g : EtPath u v) (s : Sol σ A) :
    ((spMap σ).sendPath g).trSol (ev u s) = ev v s := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_global _ (global_ev s)

theorem trSol_evalSelf (g : EtPath x y) :
    g.trSol (evalSelf x) = evalSelf y :=
  g.tr_global lisse_sol global_evalSelf

theorem trSol_comp [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    (g : EtPath x y) (s : Sol x.rv A) (f : B →ₐ[R] A) :
    g.trSol (s.comp f) = (g.trSol s).comp f :=
  g.tr_map lisse_sol lisse_sol (map_sol_comp f) s

variable [ConnectedSpace (PrimeSpectrum S)]

theorem trSol_res [Algebra S B] [Algebra.Etale S B] [Module.Finite S B]
    (g : EtPath u v) (s : Sol u.rv B) (f : Sol ((algebraMap S B).comp σ) A) :
    ((spMap σ).sendPath g).trSol (res f u s) = res f v (g.trSol s) := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ (map_res f) s

theorem trSol_tensor [Algebra R S] (g : EtPath u v) (s : Sol u.rv (S ⊗[R] A)) :
    ((spMap (algebraMap R S)).sendPath g).trSol (tensor R A u s) =
      tensor R A v (g.trSol s) := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ map_tensor s

end Site.FPath

namespace EtSite

open Site

variable [ConnectedSpace (PrimeSpectrum R)]
variable {x : (EtSite (Sp R)).pt}

theorem sp_preconnected (R : Type) [CommRing R] [PreconnectedSpace (PrimeSpectrum R)] :
    (EtSite (Sp R)).Preconnected := by
  have : PreconnectedSpace (Sp R) := inferInstanceAs (PreconnectedSpace (PrimeSpectrum R))
  exact preconnected _

theorem path_nonempty (x y : (Sp R).GeomPt) : Nonempty (EtPath x y) :=
  FPath.nonempty (sp_preconnected _) x y

theorem realize {I : Type*} [Finite I] (act : EtPath x x →* Equiv.Perm I)
    (hc : IsLocallyConstant act) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (_ : Algebra.Etale R A) (_ : Module.Finite R A)
      (e : I ≃ Sol x.rv A), ∀ g : EtPath x x, ∀ i, g.trSol (e i) = e (act g i) := by
  obtain ⟨a, ha, h⟩ := FPath.realize (sp_preconnected _) act hc
  obtain ⟨A, _, _, _, _, e, he⟩ := ha.represent
  exact ⟨A, _, _, inferInstance, inferInstance, e x, fun g i => by rw [← h]; exact g.tr_map ha lisse_sol he i⟩

variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]

theorem fixed (s : Sol x.rv A) (h : ∀ g : EtPath x x, g.trSol s = s) :
    ∃ f : A →ₐ[R] R, (evalSelf x).comp f = s := by
  obtain ⟨t, ht, e⟩ := FPath.global_of_fixed (sp_preconnected _) lisse_sol s h
  obtain ⟨f, hf⟩ := global_sol.mp ht
  exact ⟨f, (hf x).trans e⟩

variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]

theorem full (f : Sol x.rv B → Sol x.rv A)
    (h : ∀ g : EtPath x x, ∀ s, g.trSol (f s) = f (g.trSol s)) :
    ∃ m : A →ₐ[R] B, ∀ s, s.comp m = f s := by
  obtain ⟨t, ht, rfl⟩ := FPath.exists_map (sp_preconnected _) lisse_sol lisse_sol f h
  obtain ⟨m, hm⟩ := of_map ht
  exact ⟨m, hm x⟩

theorem faithful (f g : A →ₐ[R] B) (h : ∀ s : Sol x.rv B, s.comp f = s.comp g) :
    f = g := by
  have := FPath.map_unique (sp_preconnected _) lisse_sol lisse_sol
    (map_sol_comp f) (map_sol_comp g) (funext h)
  exact hom_ext _ _ (congr_fun₂ this)

theorem full_iso (e : Sol x.rv B ≃ Sol x.rv A)
    (h : ∀ g : EtPath x x, ∀ s, g.trSol (e s) = e (g.trSol s)) :
    ∃ m : A ≃ₐ[R] B, ∀ s, s.comp m.toAlgHom = e s := by
  obtain ⟨f, hf⟩ := full e h
  obtain ⟨g, hg⟩ := full e.symm fun k s =>
    e.injective (by rw [← h, e.apply_symm_apply, e.apply_symm_apply])
  have fg : f.comp g = .id .. := faithful (x := x) _ _ fun s =>
    show (s.comp f).comp g = s from by rw [hg, hf, e.symm_apply_apply]

  have gf : g.comp f = .id .. := faithful (x := x) _ _ fun s =>
    show (s.comp g).comp f = s from by rw [hf, hg, e.apply_symm_apply]
  exact ⟨.ofAlgHom f g fg gf, hf⟩

theorem mem_closure (H : Subgroup (EtPath x x)) (k : EtPath x x)
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol x.rv A), (∀ g ∈ H, g.trSol s = s) → k.trSol s = s) :
    k ∈ closure (H : Set (EtPath x x)) := by
  apply FPath.mem_closure_of_fixed (sp_preconnected _)
  intro M a ha v hv
  obtain ⟨A, _, _, _, _, e, he⟩ := ha.represent
  have eq (g : EtPath x x) : g.trSol (e x v) = e x (g.tr ha v) :=
    g.tr_map ha lisse_sol he v
  apply (e x).injective
  rw [← eq]
  exact h _ _ fun g hg => by rw [eq, hv g hg]

theorem dense (H : Subgroup (EtPath x x))
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol x.rv A), (∀ g ∈ H, g.trSol s = s) →
        ∃ f : A →ₐ[R] R, (evalSelf x).comp f = s) :
    Dense (H : Set (EtPath x x)) := fun k => mem_closure H k fun A _ _ _ _ s hs => by
  obtain ⟨f, rfl⟩ := h A s hs
  rw [k.trSol_comp, k.trSol_evalSelf]

variable [ConnectedSpace (PrimeSpectrum S)]

theorem pull_fixed {σ : R →+* S} (y : (Sp S).GeomPt)
    (s : Sol (spMap σ y).rv A)
    (h : ∀ g : EtPath y y, ((spMap σ).sendPath g).trSol s = s) :
    ∃ t, ev y t = s := by
  simp only [FPath.trSol, Geom.sendPath_tr] at h
  obtain ⟨r, hr, rfl⟩ := FPath.global_of_fixed (sp_preconnected _) (lisse_sol.pull _) s h
  obtain ⟨t, ht⟩ := of_global hr
  exact ⟨t, ht y⟩

variable [Algebra R S]

theorem send_surjective (R : Type) [CommRing R] [ConnectedSpace (PrimeSpectrum R)] [Algebra R S]
    [IsIntegrallyClosedIn R S] (y : (Sp S).GeomPt) :
    Function.Surjective ((spMap (algebraMap R S)).sendLoop y) := by
  intro k
  let H := (spMap (algebraMap R S)).sendLoop y
  change k ∈ Set.range H
  apply (isCompact_range ((spMap (algebraMap R S)).continuous_sendLoop y)).isClosed.closure_subset
  refine dense ((spMap (algebraMap R S)).sendLoop y).range ?_ k
  intro A _ _ _ _ s h
  obtain ⟨t, rfl⟩ := pull_fixed (σ := algebraMap R S) y s fun g => h _ ⟨g, rfl⟩
  let := t.toRingHom.toAlgebra
  have : IsScalarTower R A S := .of_algebraMap_eq fun r => (t.commutes r).symm
  refine ⟨IsIntegralClosure.lift R R S, Sol.ext fun a => ?_⟩
  change (y.push (Sp.map (algebraMap R S))).rv (IsIntegralClosure.lift R R S a) = y.rv (t a)
  rw [rv_push, RingHom.comp_apply, IsIntegralClosure.algebraMap_lift]
  rfl

private theorem factor {G H I : Type*} [Group G] [Group H] [Group I]
    [TopologicalSpace G] [TopologicalSpace H] [CompactSpace G] [T2Space H]
    (f : G →* H) (hc : Continuous f) (hs : Function.Surjective f)
    (g : G →* I) (hg : IsLocallyConstant g) (hk : f.ker ≤ g.ker) :
    ∃ h : H →* I, IsLocallyConstant h ∧ ∀ x, h (f x) = g x := by
  let h := f.liftOfSurjective hs ⟨g, hk⟩
  have hf : h.comp f = g := MonoidHom.liftOfRightInverse_comp ..
  refine ⟨h, fun s => (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.mp ?_,
    DFunLike.congr_fun hf⟩
  change IsOpen ((h.comp f) ⁻¹' s)
  rw [hf]
  exact hg s

/-- Descent of a finite étale algebra along an integrally closed inclusion,
if its monodromy kills the kernel. -/
theorem descend [IsIntegrallyClosedIn R S] (y : (EtSite (Sp S)).pt)
    (C : Type) [CommRing C] [Algebra S C] [Algebra.Etale S C] [Module.Finite S C]
    (h : ∀ g : EtPath y y,
      (spMap (algebraMap R S)).sendPath g = 1 → g.trSol (A := C) = .refl _) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B)
      (_ : Algebra.Etale R B) (_ : Module.Finite R B),
      Nonempty (S ⊗[R] B ≃ₐ[S] C) := by
  have l : (sol S C).Lisse := lisse_sol
  have := l.finite y
  obtain ⟨act, hc, ha⟩ := factor _ (Geom.continuous_sendLoop ..)
    (send_surjective R y) _ (FPath.locallyConstant_action l y) (fun g hg => h g hg)
  obtain ⟨B, _, _, _, _, e, he⟩ := realize act hc
  let e' := e.trans (tensor R B y).symm
  have eq (g : EtPath y y) (s) : g.trSol (e' s) = e' (g.trSol s) := by
    apply (tensor R B y).injective
    rw [← g.trSol_tensor]
    simp only [e', Equiv.trans_apply, Equiv.apply_symm_apply, he]
    rw [show (spMap _).sendPath g = (spMap _).sendLoop y g from rfl, ha]
    rfl
  obtain ⟨m, _⟩ := full_iso e' eq
  exact ⟨B, _, _, inferInstance, inferInstance, ⟨m⟩⟩

end EtSite

namespace EtSite

open scoped Classical
open Site

variable [ConnectedSpace (PrimeSpectrum R)] {x : (EtSite (Sp R)).pt}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]

theorem invariant_idem (P : Sol x.rv A → Prop)
    (h : ∀ (g : EtPath x x) s, P (g.trSol s) ↔ P s) :
    ∃ a : A, IsIdempotentElem a ∧
      ∀ y (g : EtPath x y) s, g.trSol s a = if P s then 1 else 0 := by
  obtain ⟨f, hf, eq⟩ := FPath.exists_map (sp_preconnected _) lisse_sol
    (Sheets.lisse_const _ Prop) P (fun g s => by rw [FPath.tr_const]; exact propext (h g s).symm)
  rw [map_sol_iff] at hf
  have hu : (Sheets.const (EtSite (Sp R)) Prop).AffGood (fun x (_ : Sol x.rv A) => True) :=
    Sheets.global_const _ _ _
  obtain ⟨a, idem, ea⟩ := hf.equalizer hu (Sheets.isLocal_const _ _)
  refine ⟨a, idem, fun y g s => ?_⟩
  have e := g.tr_map lisse_sol (Sheets.lisse_const _ Prop) (map_sol_iff.mpr hf) s
  rw [FPath.tr_const, eq, Equiv.refl_apply] at e
  rw [ea, FPath.trSol, ← e]
  simp

variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
open Algebra.TensorProduct (includeLeft includeRight)

/-- To record an invariant zero/one value on pairs of geometric solutions on A and B,
the coefficients in a basis of A can be taken in B. -/
theorem transfer_idem {I : Type*} [Fintype I] (b : Module.Basis I R A)
    (P : Sol x.rv A → Sol x.rv B → Prop)
    (h : ∀ (g : EtPath x x) s t, P (g.trSol s) (g.trSol t) ↔ P s t) :
    ∃ c : I → B, IsIdempotentElem (∑ i, c i ⊗ₜ[R] b i) ∧
      ∀ y (g : EtPath x y) s t,
        ∑ i, g.trSol t (c i) * g.trSol s (b i) = if P s t then 1 else 0 := by
  have : Algebra.Etale R (B ⊗[R] A) := .comp _ B _
  have : Module.Finite R (B ⊗[R] A) := .trans B _
  obtain ⟨J, hJ, e⟩ := invariant_idem (fun z : Sol x.rv (B ⊗[R] A) =>
    P (z.comp includeRight) (z.comp includeLeft)) (fun g z => by
      rw [← g.trSol_comp, ← g.trSol_comp]; exact h ..)
  let c := fun i => (b.baseChange B).repr J i
  have Jc : ∑ i, c i ⊗ₜ[R] b i = J := by
    simpa [c, smul_tmul'] using (b.baseChange B).sum_repr J
  refine ⟨c, by rw [Jc]; exact hJ, fun y g s t => ?_⟩
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair t s

  rw [← e y g z, g.trSol_comp, g.trSol_comp, ← Jc]
  simp [← map_mul]

end EtSite

/-- Kummer equation X^n = t for invertible n and t. -/
@[ext]
structure EtRoot (R : Type) [CommRing R] where
  n : ℕ
  ne : n ≠ 0
  t : R
  t_unit : IsUnit t
  n_unit : IsUnit (n : R)

namespace EtRoot

open Polynomial EtSite

theorem etale_adjoinRoot (f : R[X]) (hf : f.Monic) (h : f.Separable) :
    Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨a, b, e⟩ := h
  let P : StandardEtalePair R := ⟨f, hf, 1, b, a, 0, by rw [pow_zero, mul_comm, mul_comm f,
    add_comm, e]⟩
  have : IsLocalization.Away (1 : AdjoinRoot P.f)
      (Localization.Away (AdjoinRoot.mk P.f P.g)) := by
    rw [show P.g = 1 from rfl, map_one]
    infer_instance
  exact .of_equiv <| P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atOne _ _).restrictScalars R).symm

variable (P : EtRoot R)

def poly : R[X] := X ^ P.n - C P.t

theorem monic : P.poly.Monic := monic_X_pow_sub_C _ P.ne

theorem separable : P.poly.Separable := separable_X_pow_sub_C_unit P.t_unit.unit P.n_unit

abbrev Alg := AdjoinRoot P.poly

instance : Algebra.Etale R P.Alg := etale_adjoinRoot _ P.monic P.separable

instance : Module.Finite R P.Alg := Module.Finite.of_basis (AdjoinRoot.powerBasis' P.monic).basis

def root : P.Alg := AdjoinRoot.root P.poly

theorem root_pow : P.root ^ P.n = algebraMap R P.Alg P.t := by
  have h : eval₂ (algebraMap R P.Alg) P.root (X ^ P.n - C P.t) = 0 := AdjoinRoot.eval₂_root P.poly
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h

def lift (σ : R →+* S) (a : S) (h : a ^ P.n = σ P.t) : Sol σ P.Alg :=
  ⟨AdjoinRoot.lift σ a (by simp [poly, h]), fun _ => AdjoinRoot.lift_of ..⟩

@[simp] theorem lift_root (σ : R →+* S) (a : S) (h) : P.lift σ a h P.root = a :=
  AdjoinRoot.lift_root (h := by simp [poly, h]) ..

def equiv (σ : R →+* S) : Sol σ P.Alg ≃ {z : S // z ^ P.n = σ P.t} where
  toFun s := ⟨s P.root, by rw [← map_pow, root_pow, Sol.commutes]⟩
  invFun z := P.lift σ z z.property
  left_inv s := by
    let u := P.lift σ (s P.root) (by rw [← map_pow, root_pow, Sol.commutes])
    have : u.toRingHom = s.toRingHom :=
      AdjoinRoot.ringHom_ext (RingHom.ext fun r => (u.commutes r).trans (s.commutes r).symm)
        (P.lift_root ..)
    have := DFunLike.congr_fun this
    exact Sol.ext this
  right_inv z := Subtype.ext (P.lift_root ..)

abbrev Roots (x : (EtSite (Sp R)).pt) := {z : x.Ω // z ^ P.n = x.rv P.t}

def base (σ : R →+* S) : EtRoot S :=
  ⟨P.n, P.ne, σ P.t, P.t_unit.map σ, by rw [← map_natCast σ]; exact P.n_unit.map σ⟩

variable [ConnectedSpace (PrimeSpectrum R)] {x y z : (EtSite (Sp R)).pt}

def tr (g : EtPath x y) : P.Roots x ≃ P.Roots y :=
  (P.equiv _).symm.trans (g.trSol.trans (P.equiv _))

@[simp] theorem tr_refl : P.tr (.refl x) = .refl _ := by ext; simp [tr]
@[simp] theorem tr_trans (g : EtPath x y) (k : EtPath y z) :
    P.tr (g.trans k) = (P.tr g).trans (P.tr k) := by ext; simp [tr]

theorem locallyConstant_tr : IsLocallyConstant (P.tr (x := x) (y := y)) :=
  Site.FPath.locallyConstant_trSol.comp (fun e => (P.equiv _).symm.trans (e.trans (P.equiv _)))

/-- Graph of transport. -/
def Moves (g : EtPath x y) (u : x.Ω) (v : y.Ω) : Prop :=
  ∃ s : Sol x.rv P.Alg, u = s P.root ∧ v = g.trSol s P.root

theorem moves_tr (g : EtPath x y) (u : P.Roots x) :
    P.Moves g u (P.tr g u) :=
  ⟨(P.equiv _).symm u, (P.lift_root _ _ u.2).symm, rfl⟩

variable {P} {g : EtPath x y} {u : x.Ω} {v : y.Ω}

theorem Moves.unique (h : P.Moves g u v) {v'} (h' : P.Moves g u v') : v = v' := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨s', e, rfl⟩ := h'
  obtain rfl : s = s' := (P.equiv _).injective (Subtype.ext e)
  rfl

theorem Moves.eq_tr (h : P.Moves g u v) {t : P.Roots x} (ht : t.val = u) :
    v = (P.tr g t).val :=
  h.unique (ht ▸ P.moves_tr g t)

theorem moves_of_sol (P : EtRoot R) (g : EtPath x y)
    [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
    (s : Sol x.rv A) (a : A) (h : a ^ P.n = algebraMap R A P.t) :
    P.Moves g (s a) (g.trSol s a) := by
  let f := Sol.equivAlgHom (P.lift _ a h)
  have e : f P.root = a := P.lift_root _ _ h
  exact ⟨s.comp f, by rw [Sol.comp_apply, e], by rw [g.trSol_comp, Sol.comp_apply, e]⟩

theorem Moves.pow (h : P.Moves g u v) (Q : EtRoot R) (k : ℕ)
    (hn : P.n = Q.n * k) (ht : P.t = Q.t) :
    Q.Moves g (u^k) (v^k) := by
  obtain ⟨s, rfl, rfl⟩ := h
  rw [← map_pow, ← map_pow]
  exact Q.moves_of_sol g s _ (by rw [← pow_mul', ← hn, root_pow, ht])

theorem Moves.mul {Q : EtRoot R} (h : P.Moves g u v) {u' v'} (h' : Q.Moves g u' v')
    (L : EtRoot R) (hn : P.n = L.n) (hn' : Q.n = L.n) (ht : P.t * Q.t = L.t) :
    L.Moves g (u * u') (v * v') := by
  have : Algebra.Etale R (P.Alg ⊗[R] Q.Alg) := .comp _ P.Alg _
  have : Module.Finite R (P.Alg ⊗[R] Q.Alg) := .trans P.Alg _
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair s t
  rw [g.trSol_comp, g.trSol_comp, Sol.comp_apply, Sol.comp_apply, Sol.comp_apply,
    Sol.comp_apply, ← map_mul, ← map_mul]
  exact L.moves_of_sol g z _ (by
    rw [mul_pow, ← map_pow, ← map_pow, ← hn, P.root_pow, hn, ← hn', Q.root_pow,
      AlgHom.commutes, AlgHom.commutes, ← map_mul, ht])

theorem Moves.eq_refl {u v : x.Ω} (h : P.Moves (.refl x) u v) : u = v := by
  obtain ⟨s, rfl, rfl⟩ := h
  simp

variable (P) {x' y' : (EtSite (Sp S)).pt}

theorem moves_ev (σ : R →+* S) (g : EtPath x' y') (a : S) (h : a ^ P.n = σ P.t) :
    P.Moves ((spMap σ).sendPath g) (x'.rv a) (y'.rv a) :=
  ⟨ev x' (P.lift _ a h), by rw [ev_apply, lift_root], by rw [g.trSol_ev, ev_apply, lift_root]⟩

theorem moves_base [ConnectedSpace (PrimeSpectrum S)] (σ : R →+* S) (g : EtPath x' y')
    {u v} (h : (P.base σ).Moves g u v) :
    P.Moves ((spMap σ).sendPath g) u v := by
  let Q := P.base σ
  let f := P.lift ((algebraMap S Q.Alg).comp σ) Q.root Q.root_pow
  have e : f P.root = Q.root := P.lift_root _ _ Q.root_pow
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨res f _ s, by rw [res_apply, e], by rw [g.trSol_res, res_apply, e]⟩

end EtRoot

end OAI.NumberTheory.Transcendence
