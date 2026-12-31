module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Tight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Sends
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

/-!
# Lifting a given secant
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open Arith WireSys

variable {B B' : Base} [B.Valid] [B'.Valid] [B.R.Ambient]
  {T : Tower B} [T.Valid] [T.product.Valid]
  {I J : Type} [Finite J] {U : UFrame I}
  {m : Map B.R B'.R} {p : Passage U (fun _ => B.R) B'.R} (d : Diagonal p m)
  {mark : Option J} {z : I → J → T.Z} (hz : T.Early z U.f mark)

variable [U.CI] [TowerCompletionAPI]

include hz

theorem insert_core (pr : B.R.Pricing)
    {S : WireSys B.R.N} {Q : UL U (fun _ => T.unary) S}
    {f : (T.prod J).Emb S} (hf : T.IsSecant z Q f) :
    ∃ g : T.EmbedsAt J B' m, ∀ {X} (q : (T.prod J).pred X) (r : I → T.unary.pred X),
      Q.cls r = f q → d.Sends (fun i => (r i).val) (g q) := by
  choose r hr using (fun X (q : (T.prod J).pred X) => Q.surj (f q))
  choose g hg using (fun X (q : (T.prod J).pred X) =>
    (d.bridge (B.R.ofN X)).exists_Cut_of_tight
      (tight_product d hz pr hf q (r X q) (hr X q)))
  have send {X} (q : (T.prod J).pred X) (s : I → T.unary.pred X) (h : Q.cls s = f q) :
      d.Sends (fun i => (s i).val) (g X q) := by
    apply (hg X q).congr_dist
    have e := Q.tendsto_dist (r X q) s
    rw [hr, h, dist_self] at e
    exact e
  refine ⟨{
    app := g _
    app_top := ?_
    app_bot := ?_
    app_sup := ?_
    app_inf := ?_
    app_map := ?_
    app_pre := ?_
    app_cyl := ?_
    rk_app := ?_
  }, send⟩
  · intro X
    exact (send ⊤ (fun _ => ⊤) (by simp)).unique (d.bridge _).Cut_top
  · intro X
    exact (send ⊥ (fun _ => ⊥) (by simp)).unique (d.bridge _).Cut_bot
  · intro X u v
    exact (send _ (fun i => r X u i ⊔ r X v i) (by simp [hr])).unique
      ((hg X u).sup (hg X v))
  · intro X u v
    exact (send _ (fun i => r X u i ⊓ r X v i) (by simp [hr])).unique
      ((hg X u).inf (hg X v))
  · intro X Y k u
    exact (send _ (fun i => T.unary.map k (r X u i)) (by simp [hr])).unique
      (Diagonal.Sends.map (d := d) (hg X u) k)
  · intro X Y k u
    exact (send _ (fun i => T.unary.pre k (r Y u i)) (by simp [hr])).unique
      (Diagonal.Sends.pre (d := d) (hg Y u) k)
  · intro Y X u
    exact (send _ (fun i => T.unary.ten.cyl Y (r X u i)) (by simp [hr])).unique
      (Diagonal.Sends.cyl (d := d) (hg X u) Y)
  · intro X u
    have h := Q.tendsto_rk (r X u)
    rw [hr, f.rk_app] at h
    exact tendsto_nhds_unique (hg X u).tendsto_rk h

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
