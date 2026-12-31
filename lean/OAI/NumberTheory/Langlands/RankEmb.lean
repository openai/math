module

public import OAI.NumberTheory.Langlands.PPLengthBasic

/-!
# Rank-preserving embeddings of predicate systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankPP


variable {C : Ac} {G : Type} [AddCommGroup G] [PartialOrder G] {S T U : RankPP C G} {X : C}

/-- Homomorphism preserving the designated rank. -/
structure Emb (S T : RankPP C G) extends S.Hom T where
  len_app {X : C} (p : S.pred X) : T.len (app p) = S.len p

attribute [simp] Emb.len_app

instance : Coe (S.Emb T) (S.Hom T) := ⟨Emb.toHom⟩

instance : CoeFun (S.Emb T) (fun _ => {X : C} → S.pred X → T.pred X) :=
  ⟨fun f => @f.toHom.app⟩

namespace Emb

@[ext] theorem ext {f g : S.Emb T} (h : ∀ {X} (p : S.pred X), f p = g p) : f = g := by
  have : f.toHom = g.toHom := RawPP.Hom.ext h
  cases f; cases g; cases this
  rfl

/-- Identity embedding. -/
protected def id (S : RankPP C G) : S.Emb S where
  toHom := .id S.toRawPP
  len_app _ := rfl

@[simp] theorem id_app (p : S.pred X) : Emb.id S p = p := rfl

/-- Composition. -/
def comp (g : T.Emb U) (f : S.Emb T) : S.Emb U where
  toHom := g.toHom.comp f
  len_app _ := by simp only [RawPP.Hom.comp_app, len_app]

@[simp] theorem comp_app (g : T.Emb U) (f : S.Emb T) (p : S.pred X) :
    g.comp f p = g (f p) := rfl

@[simp] theorem app_le_app (f : S.Emb T) {p q : S.pred X} : f p ≤ f q ↔ p ≤ q := by
  refine ⟨fun h => inf_eq_left.mp ?_, fun h => f.toHom.mono h⟩
  by_contra hne
  have hlt := S.strict (lt_of_le_of_ne inf_le_left hne)
  rw [← f.len_app, ← f.len_app p, f.app_inf, inf_eq_left.mpr h] at hlt
  exact lt_irrefl _ hlt

@[simp] theorem app_eq_app (f : S.Emb T) {p q : S.pred X} : f p = f q ↔ p = q := by
  simp only [le_antisymm_iff, app_le_app]

theorem injective (f : S.Emb T) : Function.Injective (f.app (X := X)) :=
  fun _ _ => f.app_eq_app.mp

/-- Change of base. -/
def pull {D : Ac} (f : S.Emb T) (F : AF D C) : (S.pull F).Emb (T.pull F) where
  toHom := f.toHom.pull F
  len_app p := f.len_app p

end Emb

/-- Inclusion of a subsystem. -/
def _root_.OAI.NumberTheory.Langlands.RawPP.Closed.emb (V : S.Closed) : V.rankPP.Emb S where
  toHom := V.incl
  len_app _ := rfl

namespace Emb

/-- Lift into subsystem. -/
def lift (f : S.Emb T) (V : T.Closed) (h : ∀ {X} (p : S.pred X), V.mem (f p)) :
    S.Emb V.rankPP where
  toHom := V.lift f h
  len_app p := f.len_app p

@[simp] theorem emb_lift (f : S.Emb T) (V : T.Closed) (h) (p : S.pred X) :
    V.emb (f.lift V h p) = f p := rfl

/-- Restrict to subsystems. -/
def restr (f : S.Emb T) (V : S.Closed) (W : T.Closed)
    (h : ∀ {X} {p : S.pred X}, V.mem p → W.mem (f p)) : V.rankPP.Emb W.rankPP :=
  (f.comp V.emb).lift W (fun p => h p.2)

@[simp] theorem emb_restr (f : S.Emb T) (V : S.Closed) (W : T.Closed)
    (h) (p : V.rankPP.pred X) : W.emb (f.restr V W h p) = f (V.emb p) := rfl

end Emb

end OAI.NumberTheory.Langlands.RankPP
