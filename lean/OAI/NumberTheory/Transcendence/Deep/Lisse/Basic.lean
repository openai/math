module

public import Mathlib.Data.Fintype.EquivFin
public import OAI.NumberTheory.Transcendence.Geo.Topos.Defs

/-!
# Local systems and the finite path groupoid

In the concrete points-and-sheets model of sheaves,
* `Sheets.IsLocal` says that a sheaf is a local system, i.e. locally constant.
* `Sheets.Lisse` requires in addition that the fibers are finite.
* `Site.FPath` uses these finite local systems, giving the profinite fundamental groupoid.

These notions are used both for topological spaces and for small étale sites,
e.g. in the étale–Betti comparison for suitable families over a curve
(moving the reader/writer data in paper 1).
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site.{u}} {A : S.pt → Type*} {B : S.pt → Type*}
  {a : Sheets A} {b : Sheets B}

namespace Sheets

/-- The sheaf is a local system: there are frames on a covering. -/
def IsLocal (a : Sheets A) : Prop :=
  ∀ x, ∃ (U : S.Obj) (_ : S.ptOver U x) (e : ∀ y, S.ptOver U y → (A x ≃ A y)),
    ∀ i, a.Good (fun y v => e y v i)

/-- Finite local system. -/
structure Lisse (a : Sheets A) : Prop where
  isLocal : a.IsLocal
  finite (x : S.pt) : Finite (A x)

theorem IsLocal.of_map (ha : a.IsLocal) (e : ∀ x, A x ≃ B x)
    (he : a.Map b (fun x => e x)) : b.IsLocal := by
  intro x
  obtain ⟨U, u, t, ht⟩ := ha x
  exact ⟨U, u, fun y v => (e x).symm.trans ((t y v).trans (e y)), fun i => he (ht _)⟩

theorem Lisse.of_map (ha : a.Lisse) (e : ∀ x, A x ≃ B x)
    (he : a.Map b (fun x => e x)) : b.Lisse where
  isLocal := ha.isLocal.of_map e he
  finite x := have := ha.finite x; Finite.of_equiv _ (e x)

/-- A frame for a sheaf over a chart. -/
structure Frame (a : Sheets A) (U : S.Obj) (I : Type*) where
  equiv (p : S.pt) (x : S.ptOver U p) : I ≃ A p
  good (i : I) : a.Good (fun p x => equiv p x i)

variable {U V : S.Obj} {I : Type*} {J : Type*}

instance : CoeFun (a.Frame U I) (fun _ => ∀ p, S.ptOver U p → (I ≃ A p)) :=
  ⟨Frame.equiv⟩

def Frame.res (e : a.Frame U I) (f : V ⟶ U) : a.Frame V I :=
  ⟨fun p y => e p (S.map f p y), fun i => a.res f (e.good i)⟩

def Frame.relabel (e : a.Frame U I) (f : J ≃ I) : a.Frame U J :=
  ⟨fun p y => f.trans (e p y), fun i => e.good (f i)⟩

theorem IsLocal.frame (ha : a.IsLocal) (p : S.pt) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (e : a.Frame U (A p)), e p x = .refl _ := by
  obtain ⟨U, x, e, he⟩ := ha p
  exact ⟨U, x, Frame.relabel ⟨e, he⟩ (e p x).symm, Equiv.symm_trans_self _⟩

theorem IsLocal.refine_frame (ha : a.IsLocal) {p : S.pt} (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U) (e : a.Frame V (A p)),
      S.map f p y = x ∧ e p y = .refl _ := by
  obtain ⟨W, z, d, hd⟩ := ha.frame p
  obtain ⟨V, y, f, g, hy, rfl⟩ := S.refine_pair x z
  exact ⟨V, y, f, d.res g, hy, hd⟩

theorem IsLocal.of_frames
    (h : ∀ p, ∃ (U : S.Obj) (_ : S.ptOver U p) (I : Type*), Nonempty (a.Frame U I)) :
    a.IsLocal := by
  intro p
  obtain ⟨U, x, I, ⟨e⟩⟩ := h p
  let d := e.relabel (e p x).symm
  exact ⟨U, x, d, d.good⟩

/-- Transport along equivalences of stalks. -/
def reindex (a : Sheets A) (e : ∀ p, A p ≃ B p) : Sheets B where
  Good s := a.Good (fun p x => (e p).symm (s p x))
  res f _ h := a.res f h
  locality h := a.locality h
  exists_good {p} i := by
    obtain ⟨U, x, s, hs, eq⟩ := a.exists_good ((e p).symm i)
    exact ⟨U, x, fun q y => e q (s q y), by simpa, by simp [eq]⟩
  local_eq hs ht _ x eq := by
    obtain ⟨V, y, f, hy, h⟩ := a.local_eq hs ht x (by rw [eq])
    exact ⟨V, y, f, hy, fun q z => (e q).symm.injective (h q z)⟩

theorem map_reindex (a : Sheets A) (e : ∀ p, A p ≃ B p) :
    a.Map (a.reindex e) (fun p => e p) := by
  intro U s hs
  change a.Good (fun p x => (e p).symm (e p (s p x)))
  simpa

theorem map_reindex_symm (a : Sheets A) (e : ∀ p, A p ≃ B p) :
    (a.reindex e).Map a (fun p => (e p).symm) := fun _ _ hs => hs

theorem Lisse.reindex (ha : a.Lisse) (e : ∀ p, A p ≃ B p) : (a.reindex e).Lisse :=
  ha.of_map e (a.map_reindex e)

theorem IsLocal.reindex (ha : a.IsLocal) (e : ∀ p, A p ≃ B p) : (a.reindex e).IsLocal :=
  ha.of_map e (a.map_reindex e)

end Sheets

namespace Site

/-- Fiberwise skeleton test. Avoids universe growth of finite paths. -/
structure FTest (S : Site.{u}) where
  size : S.pt → ℕ
  sheets : Sheets (fun p => Fin (size p))
  isLocal : sheets.IsLocal

abbrev FTest.obj (T : FTest S) (p : S.pt) := Fin (T.size p)

theorem FTest.lisse (T : FTest S) : T.sheets.Lisse :=
  ⟨T.isLocal, fun _ => inferInstance⟩

/-- The profinite path groupoid, using finite local systems.
Extended to any universe of coefficients by `FPath.tr`. -/
structure FPath (S : Site.{u}) (x y : S.pt) where
  test (T : FTest S) : T.obj x ≃ T.obj y
  natural {T R : FTest S} (f : T.sheets.Hom R.sheets) (i : T.obj x) :
    test R (f x i) = f y (test T i)
end Site

namespace Sheets.Lisse

/-- Choose a skeleton test presenting the sheaf. -/
structure Model (a : Sheets A) where
  test : S.FTest
  equiv (p : S.pt) : A p ≃ test.obj p
  to_map : a.Map test.sheets (fun p => equiv p)
  from_map : test.sheets.Map a (fun p => (equiv p).symm)

theorem nonempty_model (ha : a.Lisse) : Nonempty (Model a) := by
  have := ha.finite
  choose n e using fun p => Finite.exists_equiv_fin (A p)
  let e' := fun p => (e p).some
  exact ⟨⟨⟨n, a.reindex e', (ha.reindex e').isLocal⟩, e', a.map_reindex _, a.map_reindex_symm _⟩⟩

def model (ha : a.Lisse) : Model a := ha.nonempty_model.some

end Sheets.Lisse

namespace Site.FPath

variable {x y z w : S.pt}

/-- Transport the fibers of a finite local system. -/
def tr (g : S.FPath x y) (ha : a.Lisse) : A x ≃ A y :=
  (ha.model.equiv x).trans ((g.test ha.model.test).trans (ha.model.equiv y).symm)

theorem tr_map (g : S.FPath x y) (ha : a.Lisse) (hb : b.Lisse)
    {f : ∀ p, A p → B p} (hf : a.Map b f) (i : A x) :
    g.tr hb (f x i) = f y (g.tr ha i) := by
  let f' : ha.model.test.sheets.Hom hb.model.test.sheets :=
    ⟨fun p j => hb.model.equiv p (f p ((ha.model.equiv p).symm j)),
      fun _ _ hs => hb.model.to_map (hf (ha.model.from_map hs))⟩
  apply (hb.model.equiv y).injective
  simpa [tr, f'] using g.natural f' (ha.model.equiv x i)

theorem tr_hom (g : S.FPath x y) (ha : a.Lisse) (hb : b.Lisse)
    (f : a.Hom b) (i : A x) : g.tr hb (f x i) = f y (g.tr ha i) :=
  g.tr_map ha hb f.map i

theorem tr_test (g : S.FPath x y) (T : FTest S) : g.tr T.lisse = g.test T := by
  ext i
  have h := g.natural (T := T) (R := T.lisse.model.test)
    ⟨fun p => T.lisse.model.equiv p, T.lisse.model.to_map⟩ i
  change g.test _ (T.lisse.model.equiv x i) = T.lisse.model.equiv y _ at h
  simp [tr, h]

theorem test_ext {g h : S.FPath x y} (H : ∀ T, g.test T = h.test T) : g = h := by
  cases g; cases h
  congr; exact funext H

@[ext]
theorem ext {g h : S.FPath x y}
    (H : ∀ {A : S.pt → Type} {a : Sheets A} (ha : a.Lisse), g.tr ha = h.tr ha) :
    g = h := test_ext fun T => by simpa only [tr_test] using H T.lisse

protected def refl (x : S.pt) : S.FPath x x := ⟨fun _ => .refl _, fun _ _ => rfl⟩

protected def trans (g : S.FPath x y) (h : S.FPath y z) : S.FPath x z where
  test T := (g.test T).trans (h.test T)
  natural f i := by simp [natural]

protected def symm (g : S.FPath x y) : S.FPath y x where
  test T := (g.test T).symm
  natural f i := by rw [Equiv.symm_apply_eq, natural, Equiv.apply_symm_apply]

@[simp]
theorem tr_refl (x : S.pt) (ha : a.Lisse) : (FPath.refl x).tr ha = .refl _ := by
  ext; simp [tr, FPath.refl]

@[simp]
theorem tr_trans (g : S.FPath x y) (h : S.FPath y z) (ha : a.Lisse) :
    (g.trans h).tr ha = (g.tr ha).trans (h.tr ha) := by
  ext; simp [tr, FPath.trans]

@[simp]
theorem tr_symm (g : S.FPath x y) (ha : a.Lisse) : g.symm.tr ha = (g.tr ha).symm := rfl

@[simp] theorem refl_trans (g : S.FPath x y) : (FPath.refl x).trans g = g := by ext; simp
@[simp] theorem trans_refl (g : S.FPath x y) : g.trans (.refl y) = g := by ext; simp
@[simp] theorem symm_trans (g : S.FPath x y) : g.symm.trans g = .refl y := by ext; simp
@[simp] theorem trans_symm (g : S.FPath x y) : g.trans g.symm = .refl x := by ext; simp
@[simp] theorem symm_symm (g : S.FPath x y) : g.symm.symm = g := rfl
theorem symm_trans_rev (g : S.FPath x y) (h : S.FPath y z) :
    (g.trans h).symm = h.symm.trans g.symm := rfl
theorem trans_assoc (g : S.FPath x y) (h : S.FPath y z) (k : S.FPath z w) :
    (g.trans h).trans k = g.trans (h.trans k) := rfl

instance : Group (S.FPath x x) where
  mul g h := h.trans g
  one := .refl x
  inv g := g.symm
  mul_assoc _ _ _ := rfl
  one_mul := trans_refl
  mul_one := refl_trans
  inv_mul_cancel := trans_symm

theorem mul_def (g h : S.FPath x x) : g * h = h.trans g := rfl
theorem inv_def (g : S.FPath x x) : g⁻¹ = g.symm := rfl
theorem one_def : (1 : S.FPath x x) = .refl x := rfl

protected def cast (h : x = y) : S.FPath x y := h ▸ .refl _

theorem tr_cast (ha : a.Lisse) (h : x = y) :
    (FPath.cast h).tr ha = Equiv.cast (congrArg A h) := by
  subst y; exact tr_refl x ha

end Site.FPath

namespace Site

/-- Clopen predicate on a site's points. -/
def Clopen (S : Site) (P : S.pt → Prop) : Prop :=
  ∀ p, ∃ (U : S.Obj) (_ : S.ptOver U p), ∀ q, S.ptOver U q → (P p ↔ P q)

/-- Site with no nontrivial clopens. -/
def Preconnected (S : Site) : Prop :=
  ∀ ⦃P⦄, S.Clopen P → ∀ p q, (P p ↔ P q)

end Site

end OAI.NumberTheory.Transcendence
