module

public import OAI.NumberTheory.Langlands.WireSys.WireBasic
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# Embeddings of wire systems

Preserve predicate operations, cylinders and rank. Here wires are fixed; for
changing wires one can use a pullback system as target.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C]

/-- Embedding of wire systems. -/
structure Emb (S T : WireSys C) extends S.Hom T where
  app_cyl (Y : C) {X} (p : S.pred X) : app (S.ten.cyl Y p) = T.ten.cyl Y (app p)
  rk_app {X} (p : S.pred X) : rk (app p) = rk p

namespace Emb

variable {S T U V : WireSys C} {X : C}

instance : CoeFun (S.Emb T) (fun _ => {X : C} → S.pred X → T.pred X) :=
  ⟨fun f => @f.app⟩

attribute [simp] app_cyl rk_app

@[ext] theorem ext {f g : S.Emb T} (h : ∀ {X} (p : S.pred X), f p = g p) : f = g := by
  have : f.toHom = g.toHom := RawPP.Hom.ext h
  cases f; cases g
  cases this
  rfl

theorem compat (f : S.Emb T) : S.ten.Compat T.ten f.toHom := f.app_cyl

@[simp] theorem app_lcyl (f : S.Emb T) (Y : C) (p : S.pred X) :
    f (S.ten.lcyl Y p) = T.ten.lcyl Y (f p) := by
  simp only [TensorPP.lcyl, RawPP.Hom.app_map, app_cyl]

@[simp] theorem app_rect (f : S.Emb T) {Y : C} (p : S.pred X) (q : S.pred Y) :
    f (S.ten.rect p q) = T.ten.rect (f p) (f q) := by
  simp only [TensorPP.rect, RawPP.Hom.app_inf, app_cyl, app_lcyl]

theorem mass_eq (f : S.Emb T) (X : C) : S.mass X = T.mass X := by
  simpa only [RawPP.Hom.app_top, rk_top] using (f.rk_app (⊤ : S.pred X)).symm

@[simp] theorem gap_app (f : S.Emb T) (p q : S.pred X) :
    gap (f p) (f q) = gap p q := by
  rw [gap, ← f.app_inf, rk_app, rk_app]; rfl

@[simp] theorem dist_app (f : S.Emb T) (p q : S.pred X) :
    dist (f p) (f q) = dist p q := by
  simp only [dist_eq_rdist, rdist, gap_app]

theorem injective (f : S.Emb T) : Function.Injective (f.app (X := X)) := by
  intro p q e
  apply dist_eq_zero.mp
  rw [← f.dist_app, e, dist_self]

@[simp] theorem app_inj (f : S.Emb T) {p q : S.pred X} : f p = f q ↔ p = q :=
  f.injective.eq_iff

@[simp] theorem app_le_app (f : S.Emb T) {p q : S.pred X} : f p ≤ f q ↔ p ≤ q := by
  rw [← gap_nonpos, gap_app, gap_nonpos]

theorem independent (f : S.Emb T) [T.Independent] : S.Independent := by
  constructor
  intro X Y p q
  rw [← f.rk_app, app_rect, rk_rect, rk_app, rk_app]

/-- Identity embedding. -/
protected def id (S : WireSys C) : S.Emb S where
  toHom := .id _
  app_cyl _ _ _ := rfl
  rk_app _ := rfl

@[simp] theorem id_app (p : S.pred X) : Emb.id S p = p := rfl

/-- Composition of embeddings. -/
def comp (g : T.Emb U) (f : S.Emb T) : S.Emb U where
  toHom := g.toHom.comp f.toHom
  app_cyl Y _ p := by simp only [RawPP.Hom.comp_app, app_cyl]
  rk_app p := by simp only [RawPP.Hom.comp_app, rk_app]

@[simp] theorem comp_app (g : T.Emb U) (f : S.Emb T) (p : S.pred X) :
    (g.comp f) p = g (f p) := rfl

@[simp] theorem comp_id (f : S.Emb T) : f.comp (.id S) = f := rfl

@[simp] theorem id_comp (f : S.Emb T) : (Emb.id T).comp f = f := rfl

theorem comp_assoc (h : U.Emb V) (g : T.Emb U) (f : S.Emb T) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] theorem comp_inj_right (g : T.Emb U) {f₁ f₂ : S.Emb T} :
    g.comp f₁ = g.comp f₂ ↔ f₁ = f₂ := by
  constructor
  · intro h
    exact ext fun p => g.injective (congrArg (fun f => f p) h)
  · rintro rfl
    rfl

end Emb
end OAI.NumberTheory.Langlands.WireSys
