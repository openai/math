module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Window
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! Simulating pictures in annual arithmetic -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open Pair Pair.Illum Filter Bench
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I J K : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} (e : Spool f U)

local notation "P" => U.ranked (fun _ => f.H)
local notation "Q" => U.ranked (fun _ => f.W.C)
local notation "F" => e.toEcho.F
local notation "A" => e.toEcho.A
local notation "S" => e.z.act
local notation "Δ" => U.rankedDiagT f.H

variable {X Y Z : (U.ranked (fun _ => f.W.C)).cat}

open scoped Topology
variable {e}

/-- Correspondence between a path (or matrix or other calculation) and
a component calculation at the very windows. -/
def Trace (w : Window e X) (v : Window e Y) (g : Mor X Y) (r : PYear w.x v.x) :=
  g ≫ₐ v.slot.hom = w.slot.hom ≫ₐ (F).map ((P).map _ _ r)

variable (w : Window e X) (v : Window e Y)

lemma trace_zero : Trace w v 0 (fun _ => 0) := by
  simp [Trace]

lemma trace_id : Trace w w (aid _) (fun _ => aid _) := by
  simp [Trace]

variable {w v} {z : Window e Z}
variable {g : Mor X Y} {r : PYear w.x v.x}

lemma Trace.tendsto (t : Trace w v g r) :
    Tendsto (fun i => (len _).rk (r i)) U.f (𝓝 ((len _).rk g)) := by
  unfold Trace at t
  rw [← (len _).rk_seq_monic g v.slot.hom_monic,t,(len _).rk_epic_seq w.slot.hom_epic,
    e.toEcho.scales.rk_eq]
  exact (U.ranked_transfers _).rk _ _ _

lemma Trace.seq (t : Trace w v g r) {h s} (t' : Trace v z h s) :
    Trace w z (g ≫ₐ h) (fun i => r i ≫ₐ s i) := by
  unfold Trace at *
  rw [Mor.seq_assoc,t',raₐ% t,(P).map_seq,AF.map_seq]

lemma Trace.plus (t : Trace w v g r) {h s} (t' : Trace w v h s) :
    Trace w v (g+h) (fun i => r i + s i) := by
  unfold Trace at *
  rw [Mor.add_seq,t,t',(P).map_add,AF.map_add,Mor.seq_add]

lemma Trace.neg (t : Trace w v g r) :
    Trace w v (-g) (fun i => -r i) := by
  unfold Trace at *
  rw [Mor.neg_seq,t,(P).map_neg,AF.map_neg,Mor.seq_neg]

variable (e)

/-- Simultaneous approximation of the entire diagram with spectators. -/
lemma model [U.CI] [Countable J] [Countable K] (X : J → (Q).cat) (s t : K → J)
    (g : ∀ k, Mor (X (s k)) (X (t k))) :
    ∃ m : ∀ j, Window e (X j),
      ∀ k, ∃ r, Trace (m (s k)) (m (t k)) (g k) r := by
  let l j := (window e (X j)).some
  let a k := (l _).slot.inv ≫ₐ g k ≫ₐ (l _).slot.hom
  obtain ⟨p,u,h⟩ := mirrors e (fun j => (l j).x) s t a
  let pulse := p.pulse e (p.d.paid e u)
  let m j : Window e (X j) := ⟨_,(l j).slot.trans (pulse j)⟩
  refine ⟨m,fun k => ?_⟩
  obtain ⟨z,hz⟩ := h k
  refine ⟨p.net z, ?_⟩
  change a k ≫ₐ (pulse _).hom = _ at hz
  change g k ≫ₐ (l _).slot.hom ≫ₐ (pulse _).hom =
    ((l _).slot.hom ≫ₐ (pulse _).hom) ≫ₐ (F).map ((f.via U).map z)
  rw [Mor.seq_assoc,← hz]
  simp [a,Mor.seq_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
