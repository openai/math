module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Stand.Screening
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cashier.Teller
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shore
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Collect

/-!
# Signing to obtain a family of offers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Salaire

set_option autoImplicit false

variable [Serre.Available.{0}] [Db.Law] {X Y F : Face}
  {O : Objective (f.years I) U Y m} {g : Focus O}
  {Z : Type} [GeneralizedBooleanAlgebra Z] {e : Spool f U}

namespace Stand

variable {x : Cashier g} {s : Photo f U m} {a : O.Scope}
  (b : Stand X Y F s) (d : Bool)
  (k : Camera e g) (l : Lens g)
  (K : ∀ i : a.Eye, Z → Sb ((l.shot i).wire ⊗ₒ s.wire))
  (mass : a.Eye → Z → ℝ)
  {w : Wage U (f.lamp m) Z} (cost : O.D → ℚ) {r : Wage.Rates Z} (Ω : Z)

abbrev size := (b.wheel d).watch.width

theorem offers [CanvasLaw] [Salaire.Law] [U.CI]
    (cash : x.Ready) (v : a.Open)
    (pay : w.Pays (m.station U F) r)
    (el : Elastic w.pose r)
    (honest : w.Honest x.actor.v (b.wheel d).watch cost x.actor.E x.actor.t)
    (pose : ∀ i : a.Eye, w.pose (b.size d i.w) (cost i.fee))
    (claim : ∀ p (hp : O.Prints p),
      (b.visit d x k l p (O.root_live hp)).Monic ∧
      (b.visit d x k l p (O.root_live hp)).range = w.cut (b.size d (O.w p)) (cost (O.fee p)) _)
    (soak : ∀ i z, (f.see U).sub (K i z) =
      (b.visit d x k l i.p i.live).pull (w.recipe.k (b.size d i.w) _ z))
    (wave : ∀ i : a.Eye, ∃ n, Hold.Wave (f.years I) U m F
      ((b.wheel d).joint x.actor O.root i.p) (b.size d i.w) n 1)
    (earn : ∀ i, mass i = r.earn (b.size d i.w) (cost i.fee)) :
    ∃ T, ∃ d : Z → Mor (k.world s.wire) T, Cashier.Collected k l K mass Ω d := by
  obtain ⟨n,val⟩ := cash.valid
  let c := x.contract (b.wheel d) w cost Ω
  refine Cashier.collect (c := c) (d := b.wheel d) (pin := k.pin s) ?_ cash.movie.sharp val cash.inst
  have width p : x.actor.width O.root p = _ := O.width_plate p
  have fee p : x.actor.fee O.root p = _ := O.fee_plate p
  have prints p (h : c.ok O.root p) : O.Prints p := by
    rw [Contract.ok, width, fee] at h
    exact h.1
  refine ⟨cash.sign Ω v pay el honest pose, fun p h => ⟨h.1,h.1⟩,
    fun p h _ _ => (claim p (prints p h)).1,?_,?_,?_,?_⟩
  · intro p h _ _
    rw [Cashier.packet,Gear.width,width,Cashier.pay,Contract.due,fee]
    exact (claim p (prints p h)).2
  · intro i; rw [Contract.ok,width,fee]; exact ⟨i.ok.live,pose i⟩
  · intro i z h; rw [Cashier.packet,Gear.width,width]; exact soak i z
  · intro i
    obtain ⟨_,wi⟩ := wave i
    rw [Cashier.packet,Gear.width,width,Cashier.pay,Contract.due,fee]
    exact ⟨r,pay.amount (pose i) wi,earn i⟩

end Stand
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
