module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.ObsDefs

/-!
# Specialization between wire systems

A *specialization* of wire systems preserves incidences, ranks and cylinders.
It need not preserve all PP operations. We use this for passage to residues
and finite windows, where we can still specialize any given cut.
See `WireSys.Emb` for the stronger notion with exact preservation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C]

/-- Compatibility with cylinders. -/
def TensorPP.SpCompat {P Q : RawPP C} (T : TensorPP P) (U : TensorPP Q) (o : SpMap P Q) : Prop :=
  ∀ (Y : C) {X} (p : P.pred X), o.sp (T.cyl Y p) = U.cyl Y (o.sp p)

namespace WireSys

/-- Specialization with incidence, rank, and cylinder compatibility. -/
structure Spec (S T : WireSys C) extends SpMap S.toRawPP T.toRawPP where
  rk_sp {X} (p : S.pred X) : rk (sp p) = rk p
  sp_cyl (Y : C) {X} (p : S.pred X) :
    sp (S.ten.cyl Y p) = T.ten.cyl Y (sp p)

variable {S T U : WireSys C} {X : C}

namespace Spec

attribute [simp] rk_sp sp_cyl

theorem compat (f : S.Spec T) : S.ten.SpCompat T.ten f.toSpMap := f.sp_cyl

/-- The observation, in units of rank. -/
def obs (f : S.Spec T) : Obs S.toRankPP T.toRankPP where
  toSpMap := f.toSpMap
  scale := 1
  nonneg := zero_le_one
  len p := (rk_sp f p).trans (one_mul _).symm

@[ext]
theorem ext {f g : S.Spec T} (h : ∀ {X} (p : S.pred X), f.sp p = g.sp p) : f = g := by
  have : @f.sp = @g.sp := by
    funext X p
    exact h p
  rcases f with ⟨⟨⟩,_⟩
  rcases g with ⟨⟨⟩,_⟩
  cases this
  rfl

/-- Composition of specializations. -/
def comp (g : T.Spec U) (f : S.Spec T) : S.Spec U where
  sp p := g.sp (f.sp p)
  sp_bot := by simp
  sp_top := by simp
  inc h _ _ hp := g.inc h (f.inc h hp)
  rk_sp _ := by simp
  sp_cyl _ _ := by simp

@[simp] theorem comp_sp (g : T.Spec U) (f : S.Spec T) (p : S.pred X) :
    (g.comp f).sp p = g.sp (f.sp p) := rfl

end Spec

/-- An embedding is in particular a specialization. -/
def Emb.spec (f : S.Emb T) : S.Spec T where
  sp := f.app
  sp_bot := f.app_bot
  sp_top := f.app_top
  inc h _ _ hp := by
    rw [← f.app_map]
    exact f.app_le_app.mpr hp
  rk_sp := f.rk_app
  sp_cyl := f.app_cyl

@[simp] theorem Emb.spec_sp (f : S.Emb T) (p : S.pred X) : f.spec.sp p = f p := rfl

/-- Identity specialization. -/
protected def Spec.id (S : WireSys C) : S.Spec S := (Emb.id S).spec

@[simp] theorem Spec.id_sp (p : S.pred X) : (Spec.id S).sp p = p := rfl

end WireSys

end OAI.NumberTheory.Langlands
