module

public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.WireSys.Echo
public import OAI.NumberTheory.Langlands.WireSys.UL
import OAI.NumberTheory.Langlands.WireSys.UL.ULHom

/-! Specializations and residual realizations into ultraproducts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys
open Filter Topology

variable {C : Ac} [Tensor C] {S T R : WireSys C} {X : C} {I : Type} {U : UFrame I}

namespace UL

variable {D : I → WireSys C} (Q : UL U D T) (f : ∀ i, S.Spec (D i))

def liftSpec : S.Spec T where
  sp x := Q.cls fun i => (f i).sp x
  sp_top := by simp
  sp_bot := by simp
  inc a _ _ h := by
    rw [← Q.cls_map]
    exact Q.cls_le (Eventually.of_forall fun i => (f i).inc a h)
  sp_cyl _ _ := by simp
  rk_sp _ := tendsto_nhds_unique (Q.tendsto_rk _) (by simp)

@[simp] lemma liftSpec_sp (x : S.pred X) :
    (Q.liftSpec f).sp x = Q.cls fun i => (f i).sp x := rfl

end UL

namespace Echo

variable {Z : Type*} {l : Filter Z} (e : S.Echo T l) {z : I → Z}
  (Q : UL U (fun _ => T) R)

def emb (hz : Tendsto z U.f l) : S.Emb R where
  app x := Q.cls fun i => e.rep x (z i)
  app_bot := (Q.cls_congr (hz.eventually (e.cut _).bot)).trans Q.cls_bot
  app_top := (Q.cls_congr (hz.eventually (e.cut _).top)).trans Q.cls_top
  app_inf x y := (Q.cls_congr (hz.eventually ((e.cut _).inf x y))).trans (Q.cls_inf ..)
  app_sup x y := (Q.cls_congr (hz.eventually ((e.cut _).sup x y))).trans (Q.cls_sup ..)
  app_map a x := (Q.cls_congr (hz.eventually (e.map a x))).trans (Q.cls_map ..)
  app_pre a x := (Q.cls_congr (hz.eventually (e.pre a x))).trans (Q.cls_pre ..)
  app_cyl Y _ x := (Q.cls_congr (hz.eventually (e.cyl Y x))).trans (Q.cls_cyl ..)
  rk_app x := tendsto_nhds_unique (Q.tendsto_rk _) (tendsto_const_nhds.congr'
    ((hz.eventually ((e.cut _).rank x)).mono fun _ h => h.symm))

@[simp] theorem emb_app (hz : Tendsto z U.f l) (x : S.pred X) :
    e.emb Q hz x = Q.cls fun i => e.rep x (z i) := rfl

variable {J : Type} {V : UFrame J} {S' : WireSys C}

/-- Extend an outer ultraproduct, applying a residual realization
at each cell using an inner parameter. -/
lemma exists_map (P : UL V (fun _ => S) S') {j : I → J}
    (h : Tendsto (fun i => (j i, z i)) U.f (V.f.curry l)) :
    ∃ f : S'.Emb R, ∀ {X} (x : J → S.pred X),
      f (P.cls x) = Q.cls fun i => e.rep (x (j i)) (z i) := by
  have go (p : J → Z → Prop) (hp : ∀ k, ∀ᶠ a in l, p k a) :
      ∀ᶠ i in U.f, p (j i) (z i) :=
    h.eventually (show ∀ᶠ x in V.f.curry l, p x.1 x.2 from (show ∀ᶠ k in V.f, ∀ᶠ a in l, p k a from Eventually.of_forall hp))
  have hj : Tendsto j U.f V.f := by
    intro s hs
    exact h (show ∀ᶠ x in V.f.curry l, x.1 ∈ s from
      (show ∀ᶠ k in V.f, ∀ᶠ _ in l, k ∈ s from
        (Eventually.mono hs fun _ hk => Eventually.of_forall fun _ => hk)))
  refine P.exists_desc { app := fun x => Q.cls fun i => e.rep (x (j i)) (z i)
                         app_bot := ?_
                         app_top := ?_
                         app_inf := ?_
                         app_sup := ?_
                         app_map := ?_
                         app_pre := ?_ } ?_ ?_

  · intro X
    exact (Q.cls_congr (go _ fun k => (e.cut X).top)).trans Q.cls_top
  · intro X
    exact (Q.cls_congr (go _ fun k => (e.cut X).bot)).trans Q.cls_bot
  · intro X p q
    exact (Q.cls_congr (go _ fun k => (e.cut X).sup (p k) (q k))).trans (Q.cls_sup ..)
  · intro X p q
    exact (Q.cls_congr (go _ fun k => (e.cut X).inf (p k) (q k))).trans (Q.cls_inf ..)
  · intro _ _ a p
    exact (Q.cls_congr (go _ fun k => e.map a (p k))).trans (Q.cls_map ..)
  · intro _ _ a p
    exact (Q.cls_congr (go _ fun k => e.pre a (p k))).trans (Q.cls_pre ..)
  · intro Y X p
    exact (Q.cls_congr (go _ fun k => e.cyl Y (p k))).trans (Q.cls_cyl ..)
  · intro X p
    have ht := (Q.tendsto_rk (fun i => e.rep (p (j i)) (z i))).congr'
      (go _ fun k => (e.cut X).rank (p k))
    exact (tendsto_nhds_unique ((P.tendsto_rk p).comp hj) ht) ▸ (P.tendsto_rk p)

end Echo
end OAI.NumberTheory.Langlands.WireSys
