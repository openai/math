module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cashier
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Inflation
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Honest
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.SalaryPrint

/-!
# Ready to sign a contract
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Salaire Lab
open _root_.CategoryTheory

set_option autoImplicit false

variable [Serre.Available.{0}] [Db.Law] {F : Face}
  {O : Objective (f.years I) U F m} {g : Focus O}
  {Z : Type} [GeneralizedBooleanAlgebra Z]

namespace Cashier

structure Ready (x : Cashier g) : Prop where
  valid : ∃ d, O.fol.studio.Valid O.L d
  movie : Cinematic g
  inst : x.actor.Installed

variable {x : Cashier g}

lemma Ready.head (s : Ready x) : O.head.Valid F :=
  let ⟨_,_,c⟩ := s.inst.canopy
  c.head

lemma Ready.eye {a : O.Scope} (s : Ready x) (i : a.Eye) :
    F.White i.w :=
  (s.head.bright i.ok.live).1

variable {a : O.Scope}

private lemma tail (s : Ready x) (v : a.Open) (b : x.actor.Seed)
    (p : Qty → O.D → Prop) (h : ∀ i : a.Eye, p i.w i.fee) :
    x.actor.studio.test.Tail (fun q => p (x.actor.width b q) (x.actor.fee b q)) := by
  obtain ⟨u,c,hu⟩ := v.some
  refine x.actor.tail s.head (qr (O.head.label u c)) ?_ b
  intro w d hw pos
  have eq : O.head.label u c + O.head.label (w-u) (d-c) = O.head.label w d := by
    rw [← s.head.label_add, add_sub_cancel, add_sub_cancel]
  erw [← eq, map_add, add_sub_cancel_left] at pos
  have live := s.head.live_of_pos (hw.sub (s.head.bright hu.live).1.supports) pos
  have adm : a.Allows (u + (w-u)) (c + (d-c)) :=
    ⟨s.head.live_add hu.live live, v.add hu live⟩
  rw [add_sub_cancel, add_sub_cancel] at adm
  obtain ⟨i,rfl,rfl⟩ := s.movie.wide adm
  exact h i

variable (x) (k : Gear (f.years I) U m F)
  (w : Wage U (f.lamp m) Z) (cost : O.D → ℚ) (Ω : Z)

abbrev contract : Contract x.actor Z :=
  ⟨w,cost,k.watch.face w.pose O.head cost,Ω⟩

variable {x k w cost}

lemma Ready.sign (s : Ready x) (v : a.Open)
    {r} (pay : w.Pays (m.station U k.face) r)
    (el : Elastic w.pose r)
    (honest : w.Honest x.actor.v k.watch cost x.actor.E x.actor.t)
    (pose : ∀ i : a.Eye, w.pose (k.watch.width i.w) (cost i.fee)) :
    (x.contract k w cost Ω).Valid k where
  rates := ⟨r, pay, Altitude.full s.head (fun u c _ _ h =>
    ⟨(el.scale h.2).filter_mono nhdsWithin_le_nhds,
      fun z => (el.net h.2 z).mono_left nhdsWithin_le_nhds⟩)⟩
  tail b := tail s v b _ (fun i => ⟨i.ok.live,pose i⟩)
  live h := h.1
  pose h := h.2
  sailing := honest.sailing _
  paid := by
    intro b p q hp hq f
    obtain ⟨_,_,c⟩ := s.inst.canopy
    have G := x.actor.global c.year b
    have h := honest.permit.go _ rfl G.toOK (G.use _ p.ok) (G.use _ q.ok) p.ok q.ok hp hq
      (x.actor.E.program.go_rep f)
    exact h.1.paid

end Cashier
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
