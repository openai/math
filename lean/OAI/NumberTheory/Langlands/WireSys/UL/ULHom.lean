module

public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.RankUL.ULHom
public import OAI.NumberTheory.Langlands.TensorPP.PPPi
import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor

/-!
# Embedding to and from rank ultraproducts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter Topology

namespace UL

variable {C : Ac} [Tensor C] {T R : WireSys C} {X : C}

section Lift
variable {I : Type*} {U : UFrame I} {S : I → WireSys C}

/-- Pointwise family of embeddings induces embedding into ultraproduct. -/
def lift (Q : UL U S T) (f : ∀ i, R.Emb (S i)) : R.Emb T where
  toHom := Q.toRankUL.lift fun i => (f i).toHom
  app_cyl Y _ p := by
    simp only [RankUL.lift_app, Emb.app_cyl, cls_cyl]
  rk_app p := by
    rw [RankUL.lift_app]
    exact tendsto_nhds_unique (Q.tendsto_rk _)
      (tendsto_const_nhds.congr fun i => (f i).rk_app p |>.symm)

@[simp] theorem lift_app (Q : UL U S T) (f : ∀ i, R.Emb (S i)) (p : R.pred X) :
    Q.lift f p = Q.cls (fun i => f i p) := rfl

/-- Diagonal embedding. -/
def diag (Q : UL U (fun _ => R) T) : R.Emb T :=
  Q.lift fun _ => .id R

theorem diag_app (Q : UL U (fun _ => R) T) (p : R.pred X) :
    Q.diag p = Q.cls (fun _ => p) := rfl

end Lift

variable {I : Type} {U : UFrame I} {S : I → WireSys C}
variable (Q : UL U S T)

theorem compat_toHom :
    (TensorPP.pi fun i => (S i).ten).Compat T.ten Q.toHom :=
  Q.cls_cyl

section Desc
variable (f : (RawPP.pi fun i => (S i).toRawPP).Hom R)
variable (hc : (TensorPP.pi fun i => (S i).ten).Compat R.ten f)
variable (hr : ∀ {X} (p : ∀ i, (S i).pred X), Tendsto (fun i => rk (p i)) U.f (𝓝 (rk (f p))))

include hc hr in
theorem exists_desc : ∃ g : T.Emb R, ∀ {X} (p : ∀ i, (S i).pred X), g (Q.cls p) = f p := by
  have h {X} (p : (RawPP.pi fun i => (S i).toRawPP).pred X) :
      rk (Q.toHom p) = rk (f p) :=
    tendsto_nhds_unique (Q.tendsto_rk p) (hr p)
  have k {X} (p q : (RawPP.pi fun i => (S i).toRawPP).pred X) :
      Q.toHom p ≤ Q.toHom q → f p ≤ f q := by
    conv_rhs => rw [← gap_nonpos]
    rw [← gap_nonpos, gap, gap, ← Q.toHom.app_inf, h, h, f.app_inf]
    exact id
  obtain ⟨g, hg⟩ := f.exists_descend Q.toHom (fun _ => Q.surj)
    (fun _ p q e => le_antisymm (k p q e.le) (k q p e.ge))
  have sur : Q.toHom.Surjective := fun _ => Q.surj
  refine ⟨⟨g, ?_, ?_⟩, fun p => hg p⟩
  · intro Y X x
    obtain ⟨p, rfl⟩ := sur x
    rw [← Q.compat_toHom, hg, hc, hg]
  · intro X x
    obtain ⟨p, rfl⟩ := sur x
    rw [hg, h]

/-- Induced map by universal property. -/
def desc : T.Emb R :=
  (Q.exists_desc f hc hr).choose

@[simp] theorem desc_cls (p : ∀ i, (S i).pred X) :
    Q.desc f hc hr (Q.cls p) = f p :=
  (Q.exists_desc f hc hr).choose_spec p

end Desc

variable {S' : I → WireSys C} (Q' : UL U S' R) (f : ∀ i, (S i).Emb (S' i))

theorem exists_map : ∃ g : T.Emb R, ∀ {X} (p : ∀ i, (S i).pred X),
    g (Q.cls p) = Q'.cls (fun i => f i (p i)) := by
  apply Q.exists_desc (Q'.toRankUL.lift fun i => (f i).toHom.comp (RawPP.proj _ i))
  · intro Y X p
    simp only [RankUL.lift_app, RawPP.Hom.comp_app, RawPP.proj_app, TensorPP.pi_cyl,
      Emb.app_cyl, cls_cyl]
  · intro X p
    exact (Q'.tendsto_rk (fun i => f i (p i))).congr fun i => (f i).rk_app _

/-- Map induced between ultraproducts by embeddings. -/
def mapEmb : T.Emb R := (Q.exists_map Q' f).choose

@[simp] theorem mapEmb_cls (p : ∀ i, (S i).pred X) :
    Q.mapEmb Q' f (Q.cls p) = Q'.cls (fun i => f i (p i)) :=
  (Q.exists_map Q' f).choose_spec p

end UL
end OAI.NumberTheory.Langlands.WireSys
