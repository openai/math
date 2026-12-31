module
public import OAI.NumberTheory.Langlands.Bay
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirCool

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir.River
open scoped Ac
open LatticeModifications Bench Thread Filter
open ArithmeticShtukas.Sleeve _root_.CategoryTheory DG
variable {I : Type} {R : River I} {U : UFrame I}

variable {κ : Type} {L : Lab κ} {z : κ → ℂ} {V : L.Venue}
variable {s : Performance V.C (R.thread U)}
variable [U.CI] [Serre.Available.{0}] [Db.Law] [BUP.Law] {w : Width}
local notation "D'" => D U R.P w
local notation "Q" => dPrice U R.P w
local notation "C" => Eff U R.P w
local notation "j" => cmp U R.P w

/-- A probe functor G carries annual cool and hot tests to the bulk metal. -/
structure Ping (V : L.Venue) (w : Width) (s : Performance V.C (R.thread U))
    (G : V.C.Obj ⥤ (D U R.P w).Obj) : Prop where
  enhanced : ∃ g : V.C ⟶ _, Nonempty (g.h ≅ G)
  cool (P : Price V.C.triCat) {c} (hc : 0 ≤ c)
    (bd : ∀ X, (dPrice U R.P w).mass (G.obj X) ≤ c * P.mass X)
    (X Y k) (x : ∀ d : Width, P.cost (s.ripple (R.bell U d).g X) ≤ k * (d : ℝ))
    (i : G.obj X ≅ Y) : Cool U R.P w (c*k) Y
  hot (d : Width) (n : ℕ) (X Y) (x : power (s.ripple (R.bell U d).g X) n = 0)
    (i : G.obj X ≅ Y) : Hot U R.P w (n*d.val) Y

variable [Brew]

structure Gauge (h : Bay V s) (w : Width) (G : V.C.Obj ⥤ (D U R.P w).Obj) where
  probe : h.veneer.C ⟶ Eff U R.P w
  compare : probe.h ⋙ (cmp U R.P w).h ≅ h.skin.inc ⋙ G

variable {G : V.C.Obj ⥤ (D U R.P w).Obj}
variable (p : Ping V w s G) (h : Bay V s) (hz : z ∈ L.tube)
  {c : ℝ} (hc : 0 ≤ c)
  (bd : ∀ X, (dPrice U R.P w).mass (G.obj X) ≤ c * (V.P.price z).mass X)

include p hc bd in
lemma Gauge.profile (a : Gauge h w G)
    {X : h.veneer.C.Obj} {d k} (x : (h.loom hz).Tight d k X) :
    Cool U R.P w (c*k) ((j).obj (a.probe.obj X)) ∧ Hot U R.P w (k*d.val) ((j).obj (a.probe.obj X)) := by
  have y := (h.tight hz d k X).mp x
  exact ⟨p.cool _ hc bd _ _ _ y.bound (a.compare.symm.app X),
    p.hot _ _ _ _ y.nil (a.compare.symm.app X)⟩

end OAI.NumberTheory.Langlands.Reservoir.River
end
end
