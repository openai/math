module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.EtFieldPath
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.CategoryTheory.Galois.Topology

/-!
# Étale paths on connected affine schemes

A path between two geometric points induces an isomorphism of their fiber
functors on finite étale algebras. This correspondence respects composition
and identifies the topological group of loops with the automorphism group
of the fiber functor.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.UniformMeasurement.AffinePaths

open CategoryTheory PreGaloisCategory CommAlgCat Opposite AlgebraicGeometry

variable {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]

@[expose] public section

abbrev fiber (x : (Sp R).GeomPt) :=
  letI := x.rv.toAlgebra
  FiniteEtale.fiber.{0} R x.Ω

/-- Repackage a point of a cover as a point of the fiber (same evaluation). -/
def identify (x : (Sp R).GeomPt) (A : FiniteEtale.{0} R) :
    Sol x.rv A ≃ (fiber x).obj (op A) :=
  letI := x.rv.toAlgebra
  Sol.equivAlgHom

end

variable {x y z : (Sp R).GeomPt}

private def iso (g : EtPath x y) : fiber x ≅ fiber y :=
  NatIso.ofComponents
    (fun A => FintypeCat.equivEquivIso ((identify x A.unop).symm.trans
      (g.trSol.trans (identify y A.unop)))) (by
    intro A D f
    ext s : 1
    exact congrArg (identify y D.unop)
      (g.trSol_comp ((identify x A.unop).symm s) f.unop.hom.hom))

private theorem iso_trans (g : EtPath x y) (h : EtPath y z) :
    iso (g.trans h) = iso g ≪≫ iso h := by
  ext A s
  have e := g.trSol_trans h (A := A.unop)
  exact congrArg (identify z A.unop)
    (DFunLike.congr_fun e ((identify x A.unop).symm s))

section
open OAI.NumberTheory.Transcendence.Site EtSite
structure FiberIdentification (x y : (EtSite (Sp R)).pt) where
  t : ∀ A : FiniteEtale.{0} R, Sol x.rv A ≃ Sol y.rv A
  nat {A D : FiniteEtale.{0} R} (f : A →ₐ[R] D) (s : Sol x.rv D) :
    t A (s.comp f) = (t D s).comp f

namespace FiberIdentification

variable (T : FiberIdentification x y)

lemma natural {A D : FiniteEtale.{0} R}
    (f : ∀ u : (EtSite (Sp R)).pt, Sol u.rv A → Sol u.rv D)
    (h : ∀ {u v} (g : EtPath u v) s, g.trSol (f u s) = f v (g.trSol s))
    (s) : T.t D (f x s) = f y (T.t A s) := by
  obtain ⟨m, mx⟩ := EtSite.full (f x) h
  have my (r) : r.comp m = f y r := by
    obtain ⟨g⟩ := path_nonempty x y
    obtain ⟨r,rfl⟩ := g.trSol.surjective r
    rw [← g.trSol_comp, mx, h]
  rw [← mx, T.nat, my]

variable {M N : (EtSite (Sp R)).pt → Type}
    {a : Sheets M} {b : Sheets N}

structure Medium (h : a.Lisse) where
  A : FiniteEtale.{0} R
  e (x : _) : M x ≃ Sol x.rv A
  nat {u v} (g : EtPath u v) (s) : g.trSol (e u s) = e v (g.tr h s)

lemma exists_medium (h : a.Lisse) : Nonempty (Medium h) := by
  obtain ⟨A,_,_,_,_,e,t⟩ := h.represent
  exact ⟨FiniteEtale.of R A,e,fun g s => g.tr_map h lisse_sol t s⟩

variable {h : a.Lisse} {k : b.Lisse}

def via (i : Medium h) : M x ≃ M y :=
  (i.e x).trans ((T.t _).trans (i.e y).symm)

lemma via_eq (i : Medium h) (s) : T.t _ (i.e x s) = i.e y (T.via i s) := by simp [via]

lemma via_map (i : Medium h) (j : Medium k)
    {f : ∀ u, M u → N u} (p : a.Map b f) (s) :
    T.via j (f x s) = f y (T.via i s) := by
  have t := T.natural (A := i.A) (D := j.A) (fun u z => j.e u (f u ((i.e u).symm z))) (by
    intro u v g z
    obtain ⟨z,rfl⟩ := (i.e u).surjective z
    rw [i.nat, Equiv.symm_apply_apply, Equiv.symm_apply_apply, j.nat, g.tr_map _ _ p])
    (i.e x s)
  rw [Equiv.symm_apply_apply, T.via_eq, T.via_eq, Equiv.symm_apply_apply] at t
  exact (j.e y).injective t

def path : EtPath x y where
  test a := T.via (exists_medium a.lisse).some
  natural f s := T.via_map _ _ f.map s

lemma tr_via (i : Medium h) (s) :
    T.path.tr h s = T.via i s := by
  apply (h.model.equiv y).injective
  rw [← T.path.tr_map h h.model.test.lisse h.model.to_map, FPath.tr_test]
  exact T.via_map _ _ h.model.to_map s

lemma tr_sol (A : FiniteEtale.{0} R) : T.path.trSol = T.t A := by
  ext s : 1
  exact T.tr_via (h := lisse_sol) ⟨A,fun _ => Equiv.refl _, fun _ _ => rfl⟩ s

end FiberIdentification

lemma ext_sol {g g' : EtPath x y} (e : ∀ A : FiniteEtale.{0} R, g.trSol (A := A) = g'.trSol) :
    g = g' := by
  refine FPath.test_ext fun a => ?_
  obtain ⟨i⟩ := FiberIdentification.exists_medium a.lisse
  ext s : 1
  rw [← FPath.tr_test, ← FPath.tr_test]
  apply (i.e y).injective
  rw [← i.nat g s, ← i.nat g' s, e i.A]

public theorem paths (x y : (Sp R).GeomPt)
    (t : ∀ A : FiniteEtale.{0} R, Sol x.rv A ≃ Sol y.rv A)
    (h : ∀ {A D : FiniteEtale.{0} R} (f : A →ₐ[R] D) (s : Sol x.rv D),
      t A (s.comp f) = (t D s).comp f) :
    ∃! g : EtPath x y, ∀ A, g.trSol = t A :=
  let T : FiberIdentification x y := ⟨t,h⟩
  ⟨T.path,T.tr_sol, fun _ h => ext_sol fun A => (h A).trans (T.tr_sol A).symm⟩

end

private theorem bij :
    Function.Bijective (iso (x := x) (y := y)) := by
  rw [Function.bijective_iff_existsUnique]
  intro t
  let action (A : FiniteEtale.{0} R) :=
    (identify x A).trans ((FintypeCat.equivEquivIso.symm
      (t.app (op A))).trans (identify y A).symm)
  have paths := paths x y action (by
    intro A D f s
    exact congrArg (identify y A).symm (ConcreteCategory.congr_hom
      (t.hom.naturality (FiniteEtale.ofHom f).op) (identify x D s)))
  obtain ⟨g, act, unique⟩ := paths
  refine ⟨g, ?_, fun r e => unique _ fun A => ?_⟩
  · ext A s
    exact congrArg (identify y A.unop) (DFunLike.congr_fun
      (act A.unop) ((identify x A.unop).symm s))
  · dsimp [action]
    rw [← e]
    rfl

private theorem continuous_iso :
    Continuous (Y := Aut (fiber x)) (iso (x := x) (y := x)) := by
  let loopIso : EtPath x x → Aut (fiber x) := iso
  change Continuous loopIso
  rw [(autEmbedding_isClosedEmbedding _).isInducing.continuous_iff,
    continuous_pi_iff]
  intro A
  let post (e : Sol x.rv A.unop ≃ Sol x.rv A.unop) : Aut ((fiber x).obj A) :=
    FintypeCat.equivEquivIso ((identify x A.unop).symm.trans
      (e.trans (identify x A.unop)))
  exact (Site.FPath.locallyConstant_trSol.comp post).continuous

public theorem compares :
    ∃ e : ∀ x y : (Sp R).GeomPt, EtPath x y ≃ (fiber x ≅ fiber y),
      (∀ x y g A s, ((e x y g).app (op A)).hom (identify x A s) =
        identify y A (g.trSol s)) ∧
      (∀ x y z g k, e x z (g.trans k) = e x y g ≪≫ e y z k) ∧
      (∀ x, ∃ E : EtPath x x ≃ₜ* Aut (fiber x), ∀ g, e x x g = E g) := by
  refine ⟨fun _ _ => Equiv.ofBijective iso bij, fun _ _ _ _ _ => rfl,
    fun _ _ _ => iso_trans, fun x => ?_⟩
  let e : EtPath x x ≃ Aut (fiber x) := Equiv.ofBijective iso bij
  exact ⟨⟨⟨e, fun g k => iso_trans k g⟩, continuous_iso,
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e) continuous_iso⟩, fun _ => rfl⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.UniformMeasurement.AffinePaths
