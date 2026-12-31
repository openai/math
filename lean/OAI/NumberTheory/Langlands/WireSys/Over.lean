module

public import OAI.NumberTheory.Langlands.WireSys.Pull
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.RawPP.Over

/-!
# Embeddings over tensor functors

Equivalent to embedding into a pullback if same universe. Keeps values in the
literal target to aid elaboration and rewriting. Use `T.pullEmb F p` to explicitly
coerce pulled-back cuts to cuts in T, if needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

universe u

variable {C D E : Ac} [Tensor C] [Tensor D] [Tensor E]

/-- Embedding over a tensor functor. -/
structure EmbOver (S : WireSys C) (F : TFun C D) (T : WireSys D)
    extends S.Over F.toAF T where
  app_cyl (Y : C) {X} (p : S.pred X) :
    app (S.ten.cyl Y p) = T.map (F.mul X Y).hom (T.ten.cyl (F Y) (app p))
  rk_app {X} (p : S.pred X) : rk (app p) = rk p

variable {S : WireSys C} {T : WireSys D} {U : WireSys E} {F : TFun C D} {G : TFun D E}
variable {X Y : C}

namespace EmbOver

instance : CoeFun (S.EmbOver F T) (fun _ => {X : C} → S.pred X → T.pred (F X)) :=
  ⟨fun f => @f.app⟩

attribute [simp] app_cyl rk_app

@[ext] theorem ext {f g : S.EmbOver F T} (h : ∀ {X} (p : S.pred X), f p = g p) : f = g := by
  have : f.toOver = g.toOver := RawPP.Over.ext h
  cases f; cases g
  cases this
  rfl

variable (f : S.EmbOver F T)

@[simp] theorem app_lcyl (X : C) (p : S.pred Y) :
    f (S.ten.lcyl X p) = T.map (F.mul X Y).hom (T.ten.lcyl (F X) (f p)) := by
  rw [TensorPP.lcyl, f.app_map, app_cyl, ← T.map_seq, F.braid, T.map_seq]
  rfl

@[simp] theorem app_rect (p : S.pred X) (q : S.pred Y) :
    f (S.ten.rect p q) = T.map (F.mul X Y).hom (T.ten.rect (f p) (f q)) := by
  rw [TensorPP.rect, f.app_inf, app_cyl, app_lcyl, TensorPP.rect, T.map_hom_inf]

include f in
theorem mass_eq (X : C) : S.mass X = T.mass (F X) := by
  simpa only [RawPP.Over.app_top, rk_top] using (f.rk_app (⊤ : S.pred X)).symm

@[simp] theorem gap_app (p q : S.pred X) :
    gap (f p) (f q) = gap p q := by
  rw [gap, ← f.app_inf, rk_app, rk_app]; rfl

@[simp] theorem dist_app (p q : S.pred X) :
    dist (f p) (f q) = dist p q := by
  simp only [dist_eq_rdist, rdist, gap_app]

theorem injective : Function.Injective (f.app (X := X)) := by
  intro p q e
  apply dist_eq_zero.mp
  rw [← f.dist_app, e, dist_self]

@[simp] theorem app_inj {p q : S.pred X} : f p = f q ↔ p = q :=
  f.injective.eq_iff

@[simp] theorem app_le_app {p q : S.pred X} : f p ≤ f q ↔ p ≤ q := by
  rw [← gap_nonpos, gap_app, gap_nonpos]

/-- Compose over composite functor. -/
def seq (g : T.EmbOver G U) : S.EmbOver (F.seq G) U where
  toOver := f.toOver.seq g.toOver
  app_cyl Y X p := by
    change g (f _) = _
    rw [app_cyl, g.app_map, app_cyl, ← U.map_seq]
    rfl
  rk_app p := (g.rk_app (f p)).trans (f.rk_app p)

@[simp] theorem seq_app (g : T.EmbOver G U) (p : S.pred X) : f.seq g p = g (f p) := rfl

end EmbOver

/-- Embedding over identity. -/
def Emb.embOverId {T : WireSys C} (f : S.Emb T) : S.EmbOver (.id C) T where
  toOver := f.toHom.overId
  app_cyl Y _ p := (f.app_cyl Y p).trans (T.map_aid _).symm
  rk_app p := f.rk_app p

theorem Emb.embOverId_app {T : WireSys C} (f : S.Emb T) (p : S.pred X) :
    f.embOverId p = f p := rfl

section SameUniverse
variable {C D : Ac.{u}} [Tensor C] [Tensor D]
variable {S : WireSys C} {T : WireSys D} {F : TFun C D} {X : C}

/-- As embedding into pullback. -/
def EmbOver.toEmb (f : S.EmbOver F T) : S.Emb (T.pull F) :=
  ⟨f.toOver.toHom, f.app_cyl, f.rk_app⟩

/-- From embedding into pullback. -/
def Emb.asOver (f : S.Emb (T.pull F)) : S.EmbOver F T :=
  ⟨f.toHom.asOver, f.app_cyl, f.rk_app⟩

@[simp] theorem EmbOver.toEmb_asOver (f : S.EmbOver F T) : f.toEmb.asOver = f := rfl

@[simp] theorem Emb.asOver_toEmb (f : S.Emb (T.pull F)) : f.asOver.toEmb = f := rfl

/-- Embedding from pullback. -/
def pullEmb (T : WireSys D) (F : TFun C D) : (T.pull F).EmbOver F T :=
  (Emb.id _).asOver

theorem pullEmb_app (p : (T.pull F).pred X) : T.pullEmb F p = p := rfl

theorem Emb.asOver_app (f : S.Emb (T.pull F)) (p : S.pred X) :
    f.asOver p = T.pullEmb F (f p) := rfl

@[simp] theorem EmbOver.pullEmb_toEmb_app (f : S.EmbOver F T) (p : S.pred X) :
    T.pullEmb F (f.toEmb p) = f p := rfl

@[simp] theorem Emb.pullEmb_pull_app {U : WireSys D} (f : T.Emb U) (p : (T.pull F).pred X) :
    U.pullEmb F (f.pull F p) = f (T.pullEmb F p) := rfl

end SameUniverse
end OAI.NumberTheory.Langlands.WireSys
