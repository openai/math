module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.IgniteBeam
public import OAI.NumberTheory.Langlands.LatticeModifications.FeedBeam

/-!
# Emitting through feeds
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector

open _root_.CategoryTheory DG PIT _root_.Filter
open scoped Ac

open Probe Lab

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {ι : Type} {L : Lab ι} {m : Seal.Mode}
variable {x : Lot K I} {y : Lot K J}
variable {A : Screen x e L} {B : Screen y e L}
variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι}

variable {H : Heart}
variable {R : Roll (x.seeds e) (Line ℚ d) H.C}
variable {S : Roll (y.seeds e) (Line ℚ d) H.C}
variable {a c : ℝ}

lemma ignite_feed [PricingAPI] [PrismLaw] [SealLaw] [MintLaw]
    (dense : A.Dense m) (cp : (B.sec m).Seated m)
    {i j} (hi : (A.sec m).P.Bench i) (hj : (B.sec m).P.Bench j)
    (u : (A.sec m).Feeds (H := H) (A.scene.gen m) s R a)
    (v : (B.sec m).Feeds (H := H) (B.scene.gen m) s S c)
    (high : R.High) (high' : S.High)
    (cover : s.Covers L) (ad : P.Admits)
    (w : (ad.signal e).Yoke (R.pre (x.take e)) (S.pre (y.take e))) :
    P.Emits m A B (a/c) (P.emit m A B) := by
  have p : (R.pre (x.take e)).High := fun _ => high _
  have q : (S.pre (y.take e)).High := fun _ => high' _
  have g := H.master.toGood
  refine ignite_beam dense cp ad cover g.metal (p.positive _) (q.positive _)
    ?_ ((v.pre _).beam hj g) (w.post _)
  rw [div_mul_cancel₀ _ v.pos.ne']
  exact (u.pre _).beam hi g

lemma ignite_common [PricingAPI] [PrismLaw] [SealLaw] [MintLaw]
    {I' J' : Heart} {R : Roll (x.seeds e) (Line ℚ d) I'.C}
    {S : Roll (y.seeds e) (Line ℚ d) J'.C}
    {F : AF I'.C H.C} {G : AF J'.C H.C} {r s' t : ℝ}
    (dense : A.Dense m) (cp : (B.sec m).Seated m)
    {i j} (hi : (A.sec m).P.Bench i) (hj : (B.sec m).P.Bench j)
    (u : (A.sec m).Feeds (H := I') (A.scene.gen m) s R a)
    (v : (B.sec m).Feeds (H := J') (B.scene.gen m) s S c)
    (high : R.High) (high' : S.High)
    (cover : s.Covers L) (ad : P.Admits)
    (fu : F.Scales r) (pos : 0 < r) (gv : G.Scales s') (pos' : 0 < s')
    (w : (ad.signal e).Yoke ((R.post F.inRoll).pre (x.take e))
      ((S.post G.inRoll).pre (y.take e)))
    (rate : a*r/(c*s') = t) :
    P.Emits m A B t (P.emit m A B) :=
  rate ▸ ignite_feed dense cp hi hj (u.post fu pos) (v.post gv pos') high high' cover ad w

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
