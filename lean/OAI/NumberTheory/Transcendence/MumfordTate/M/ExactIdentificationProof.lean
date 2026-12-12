module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactIdentification
import OAI.NumberTheory.Transcendence.Curves.Paths.Monodromy

/-!
# Étale paths via finite covers
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open AlgebraicGeometry Curves MeasureET ArithKit Site EtSite

variable {B : L.Base} {x y : (EtSite (Sp B.line.R)).pt}

structure Shuttle (B : L.Base) (x y : (EtSite (Sp B.line.R)).pt) where
  t : ∀ A : Cover B.line, Sol x.rv A ≃ Sol y.rv A
  nat {A D : Cover B.line} (f : A →ₐ[B.line.R] D) (s : Sol x.rv D) :
    t A (s.comp f) = (t D s).comp f

namespace Shuttle

variable (T : Shuttle B x y)

lemma natural {A D : Cover B.line}
    (f : ∀ u : (EtSite (Sp B.line.R)).pt, Sol u.rv A → Sol u.rv D)
    (h : ∀ {u v} (g : EtPath u v) s, g.trSol (f u s) = f v (g.trSol s))
    (s) : T.t D (f x s) = f y (T.t A s) := by
  obtain ⟨m, mx⟩ := EtSite.full (f x) h
  have my (r) : r.comp m = f y r := by
    obtain ⟨g⟩ := path_nonempty x y
    obtain ⟨r,rfl⟩ := g.trSol.surjective r
    rw [← g.trSol_comp, mx, h]
  rw [← mx, T.nat, my]

variable {M N : (EtSite (Sp B.line.R)).pt → Type}
    {a : Sheets M} {b : Sheets N}

structure Medium (h : a.Lisse) where
  A : Cover B.line
  e (x : _) : M x ≃ Sol x.rv A
  nat {u v} (g : EtPath u v) (s) : g.trSol (e u s) = e v (g.tr h s)

lemma exists_medium (h : a.Lisse) : Nonempty (Medium h) := by
  obtain ⟨A,_,_,_,_,e,t⟩ := h.represent
  exact ⟨Cover.ofRing B.line A,e,fun g s => g.tr_map h lisse_sol t s⟩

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

lemma tr_sol (A : Cover B.line) : T.path.trSol = T.t A := by
  ext s : 1
  exact T.tr_via (h := lisse_sol) ⟨A,fun _ => Equiv.refl _, fun _ _ => rfl⟩ s

end Shuttle

lemma ext_sol {g g' : EtPath x y} (e : ∀ A : Cover B.line, g.trSol (A := A) = g'.trSol) :
    g = g' := by
  refine FPath.test_ext fun a => ?_
  obtain ⟨i⟩ := Shuttle.exists_medium a.lisse
  ext s : 1
  rw [← FPath.tr_test, ← FPath.tr_test]
  apply (i.e y).injective
  rw [← i.nat g s, ← i.nat g' s, e i.A]

lemma along {A : Cover B.line} {x y : B.plane} (p : Path x y) (s : B.Fiber A x) :
    ∃ t, B.Along A p s t :=
  ⟨_,_,fun u => congrArg Subtype.val (A.proj_liftPath p s u)⟩

public theorem identification [EtaleAnFacts] : Identification B where
  compact _ _ := inferInstance
  locallyConstant _ _ _ := FPath.locallyConstant_trSol
  paths x y t n :=
    let T : Shuttle B x y := ⟨t,n⟩
    ⟨T.path,T.tr_sol, fun _ h => ext_sol fun A => (h A).trans (T.tr_sol A).symm⟩
  continuation A {x y} p s t := by
    obtain ⟨r,h⟩ := along p s
    refine ⟨tr_along _ _ _ _ _, fun e => ?_⟩
    rw [tr_along _ _ _ _ _ h] at e
    rwa [← ((cx B y).fiber A).symm.injective e]
  constants g A s {K} _ _ _ _ f b := by
    let u : Sol ((algebraMap B.line.R A).comp (algebraMap ℚ B.line.R)) K :=
      (Sol.equivAlgHom.symm f).ofEq (Subsingleton.elim ..)
    change res u (point B) (g.trSol s) b = _
    rw [← g.trSol_res]
    unfold spMap
    rw [inc_trSol, ← EtSite.gal_apply]
    rfl

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
