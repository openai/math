module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Walkie
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.AirOK.AirSeat
import OAI.NumberTheory.Langlands.GradeRank

/-!
# Flattening Walkies
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open ArithmeticIntersections Filter Topology

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

open Var Mirror
variable [TopologicalSpace G] [T2Space G] [U.CI] [V.CI] {M : ModeAlg}
variable {N : Ac.{0}} [Tensor N] {S : Stage M N (Raw V R)}
variable {Λ : Type} {z : I → Raw V R} {r : Negative S z Λ}
variable {π : TimeGroup G → M.Mat} {P : ∀ w E, Sb (S.room w E) → Prop}
variable {band : ∀ i, (r.tray i).Band} {H : S.Horizons}

namespace AirOK

variable {s : ∀ i, Walkie D (r.tray i)} (h : AirOK U (fun i => (s i).X))

def print : Print U r (amber (double U V) R h.fly) :=
  ⟨flatHub ..,_,fun i => (s i).g,h.pivot⟩

variable {w : Tree} {c : Col}

omit [TopologicalSpace G] [T2Space G] in
lemma rebroadcast (dock : DockLaw V D) {d : Drift M I w} {x : w.channel → ℝ}
    {a : ∀ i, w.pos → Port D (s i).X}
    {b : w.pos → Port D h.fly} (e : ∀ j, h.lift (fun i => a i j) = b j)
    {cable : ∀ i, (s i).Panel w c}
    (q : ∀ i, (s i).Reads (band i) H (d.probe i x) (a i) (cable i)) :
    Plays band H cable d x ∧ Broadcast h.print b cable := by
  refine ⟨fun i => (q i).sound, ?_⟩
  have f := h.price_fades w c a b e dock (fun i => (q i).valid)
  have s0 (K : ∀ i, Studio.cut (amber V R (s i).X) w c) (i) :
      ((1 : ℝ) : EReal) * Cabinet.price w c (a i) (K i) = (cable i).d (K i) := by
    rw [EReal.coe_one, one_mul, (q i).price]
  constructor
  · intro K
    obtain ⟨v,le,t⟩ := f.upper K
    exact ⟨v,le,t.congr (s0 _)⟩
  · intro K n
    obtain ⟨L,l,t⟩ := f.attain K n
    exact ⟨L,l,t.congr (s0 _)⟩

variable (ready : ∀ i, (s i).Ready (band i) H (gain π) P)
include ready

omit [T2Space G] [U.CI] in
lemma seated (dock : DockLaw V D) (t : Tuned U r.tray band h.print.G H)
    (p : unitary M.Mat) (x : Fin 2 → ℝ) (b : Bool) :
    ((h.cabinet (fun i => (s i).k)).seat p x b).Valid := by
  let e : Phase M .leaf := fun _ => p
  let d : Drift M I .leaf := .still e
  let y : Tree.leaf.channel → ℝ := fun j => x j.2
  have f : d.Follows U e := ⟨fun _ => tendsto_const_nhds,fun _ => tendsto_const_nhds⟩
  let a (i : I) (_ : Tree.leaf.pos) := (s i).k.seat p x b
  choose cable q using fun i => (ready i).offer .leaf .one (d.probe i y) (a i)
    (fun _ => .raw p x b (fun _ => one_smul ℝ _))
  obtain ⟨top,tiny⟩ := t .leaf .one e y d f cable (fun i => (q i).sound)
  have v (i : I) (K) : (a i ()).d K = (cable i).d K := by
    rw [(q i).price,Cabinet.price,
      (strict_compare _ _ _).unique (IsoA.isRefl_refl _),
      IsoA.refl_hom,Mor.aid_push]
    rfl
  refine h.valid (fun i => a i ()) dock (fun i => (q i).valid)
    (fun i => (v i ⊤).trans (top i)) ?_
  intro ε p
  filter_upwards [tiny ε p] with i g K
  exact (v i K).trans_le (g K)

lemma radio (dock : DockLaw V D) (cont : Continuous π)
    (unit : ∀ z, π z ∈ unitary M.Mat)
    (t : Tuned U r.tray band h.print.G H) :
    Radio h.print (h.cabinet (fun i => (s i).k)) band H (gain π) P where
  frost w c := ⟨_,fun i => (ready i).frost w c,h.frost D w c⟩
  valid := h.seated ready dock t
  cost p x b := funext fun k => congrFun ((ready k.1).fee p x b) k.2
  offer w c e x b o := by
    obtain ⟨a,d,beta,F,O⟩ := h.drift _ cont unit w e x b o
    choose cable q using fun i => (ready i).offer w c _ (a i) (O i)
    obtain ⟨plays,bc⟩ := h.rebroadcast dock beta q
    exact ⟨_,_,plays,F,bc⟩
  duo w c e x b b' o := by
    let d : Drift M I w := .still e
    choose a a' β β' O using fun j => h.duo _ _ _ _ (o j)
    have v (i) : d.probe i x = Phase.probe e x := funext fun j => one_smul ℝ _
    choose cable cable' q q' opp using fun i => (ready i).duo w c (d.probe i x)
      (fun j => a j i) (fun j => a' j i) (by rw [v]; exact fun j => O j i)
    obtain ⟨plays,bc⟩ := h.rebroadcast dock β q
    obtain ⟨plays',bc'⟩ := h.rebroadcast dock β' q'
    exact ⟨_,_,plays,plays',bc,bc',opp⟩

end AirOK

theorem airplay (dock : DockLaw V D) (cont : Continuous π)
    (unit : ∀ z, π z ∈ unitary M.Mat) (norm : ∀ i, len (Raw V R) (z i) = 1)
    (make : ∀ i, ∃ s : Walkie D (r.tray i), s.Ready (band i) H (gain π) P) :
    ∃ (Y : Clear (double U V) R) (p : Print U r (amber (double U V) R Y)),
      p.hub = flatHub U V R.G ∧ (∀ i, Fits (r.tray i) (p.G i)) ∧
      (Tuned U r.tray band p.G H → ∃ k : Cabinet D M Y, Radio p k band H (gain π) P) := by
  choose s ready using make
  have h : AirOK U (fun i => (s i).X) :=
    ⟨1, Eventually.of_forall fun i =>
      le_of_eq (((s i).g.len_eq (len _)).trans (norm i))⟩
  exact ⟨_,h.print,rfl,fun i => (ready i).fits,
    fun t => ⟨_,h.radio ready dock cont unit t⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
