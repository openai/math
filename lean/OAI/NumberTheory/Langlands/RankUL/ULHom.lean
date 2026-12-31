module

public import OAI.NumberTheory.Langlands.RankUL
public import OAI.NumberTheory.Langlands.CutsPi
public import OAI.NumberTheory.Langlands.RawPP.Over

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankUL

open Filter Topology

variable {C : Ac} {I : Type*} {U : UFrame I} {S : I → RawPP C}
  {L : ∀ i, (S i).Length ℝ} {T : RankPP C ℝ}

/-- Universal homomorphism into an ultraproduct at fixed base. -/
def lift (Q : RankUL U L T) {R : RawPP C} (f : ∀ i, R.Hom (S i)) : R.Hom T where
  app p := Q.cls fun i => f i p
  app_top := by simp
  app_bot := by simp
  app_sup := by simp
  app_inf := by simp
  app_map := by simp
  app_pre := by simp

@[simp] theorem lift_app (Q : RankUL U L T) {R : RawPP C} (f : ∀ i, R.Hom (S i)) {X} (p : R.pred X) :
    Q.lift f p = Q.cls (fun i => f i p) := rfl

/-- Universal homomorphism over a functor into an ultraproduct. -/
def liftOver (Q : RankUL U L T) {D : Ac} {R : RawPP D} {F : AF D C} (f : ∀ i, R.Over F (S i)) :
    R.Over F T where
  app p := Q.cls fun i => f i p
  app_top := by simp
  app_bot := by simp
  app_sup := by simp
  app_inf := by simp
  app_map := by simp
  app_pre := by simp

@[simp] theorem liftOver_app (Q : RankUL U L T) {D : Ac} {R : RawPP D} {F : AF D C}
    (f : ∀ i, R.Over F (S i)) {X} (p : R.pred X) :
    Q.liftOver f p = Q.cls (fun i => f i p) := rfl

section Diag

variable {S : RawPP C} {L : I → S.Length ℝ}

/-- Diagonal homomorphism in case of a fixed system (perhaps varying lengths). -/
def diag (Q : RankUL U L T) : S.Hom T where
  app p := Q.cls fun _ => p
  app_top := Q.cls_top
  app_bot := Q.cls_bot
  app_sup p q := Q.cls_sup (fun _ => p) (fun _ => q)
  app_inf p q := Q.cls_inf (fun _ => p) (fun _ => q)
  app_map f p := Q.cls_map f (fun _ => p)
  app_pre f p := Q.cls_pre f (fun _ => p)

theorem diag_app (Q : RankUL U L T) {X} (p : S.pred X) :
    Q.diag p = Q.cls (fun _ => p) := rfl

@[simp] theorem len_diag {L : S.Length ℝ} (Q : RankUL U (fun _ => L) T)
    {X} (p : S.pred X) : T.len (Q.diag p) = L p :=
  tendsto_nhds_unique (Q.tendsto_len (fun _ => p)) tendsto_const_nhds

end Diag

variable {I : Type} {U : UFrame I} {S : I → RawPP C} {L : ∀ i, (S i).Length ℝ}

/-- Projection from the product. -/
def toHom (Q : RankUL U L T) : (RawPP.pi S).Hom T :=
  Q.lift (RawPP.proj S)

theorem toHom_app (Q : RankUL U L T) {X} (p : (RawPP.pi S).pred X) :
    Q.toHom p = Q.cls p := rfl

end OAI.NumberTheory.Langlands.RankUL
