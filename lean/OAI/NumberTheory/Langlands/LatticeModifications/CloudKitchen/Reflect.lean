module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Gram.Trace
public import OAI.NumberTheory.Langlands.AbelConcrete
import OAI.NumberTheory.Langlands.SbFactor
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-!
# Literal Gram kernels through faithful reflection

A little observation for checking page kernels in an abelian model
behind the pricing viewer.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open Soot Dust
open scoped Ac

set_option autoImplicit false

variable {C D : Ac.{0}} [Abel C]

/-- Descent of factorization through a jointly monic family. -/
private theorem descend (G : AF C D) (faith : G.Faithful)
    {T : Type} {X Y Z : C} (k : T → Mor X Y) (v : T → Mor Z Y)
    (joint : ∀ {W} (f g : Mor W X), (∀ t, f ≫ₐ k t = g ≫ₐ k t) → f = g)
    {p : Mor (G Z) (G X)} (h : ∀ t, p ≫ₐ G.map (k t) = G.map (v t))
    {I : Type} [Finite I] (e : I → T)
    (covers : ∀ t, ∃ i, k (e i) = k t ∧ v (e i) = v t) :
    ∃! f, ∀ t, f ≫ₐ k t = v t := by
  let a := bipro.lift (fun i => k (e i))
  let b := bipro.lift (fun i => v (e i))
  have m : a.Monic := Mor.monic_of_cancel fun f g eq => joint f g fun t => by
    obtain ⟨i,ki,-⟩ := covers t
    have j : a ≫ₐ bipro.proj _ i = k t := (bipro.lift_proj ..).trans ki
    rw [← j,← Mor.seq_assoc,eq,Mor.seq_assoc]
  have fac : p ≫ₐ G.map a = G.map b := Gram.proj_ext G fun i => by
    rw [Mor.seq_assoc,← G.map_seq,← G.map_seq,bipro.lift_proj,bipro.lift_proj,h]
  have zero : b ≫ₐ a.range.proj = 0 := by
    apply faith
    rw [G.map_seq,← fac,Mor.seq_assoc,← G.map_seq,Mor.seq_range_proj,G.map_zero,Mor.seq_zero,G.map_zero]
  let f := a.exact_range.lift m b zero
  have lift : f ≫ₐ a = b := a.exact_range.lift_seq ..
  have all (t) : f ≫ₐ k t = v t := by
    obtain ⟨i,ki,vi⟩ := covers t
    have j : a ≫ₐ bipro.proj _ i = k t := (bipro.lift_proj ..).trans ki
    rw [← j, ← Mor.seq_assoc,lift,bipro.lift_proj,vi]
  exact ⟨f,all,fun g r => joint g f fun t => (r t).trans (all t).symm⟩

variable {N : Ac.{0}} [Tensor N] {α : Type} [DecidableEq α] {d : Finset α → ℕ+}
  {w : Weave N α} (g : Gram w.toMill d)
  (F : AF N C) (G : AF C D)

open Gram

omit [Abel C] in
private theorem map_test (faith : G.Faithful)
    (c : Cell α) {Z}
    (v : Hue d → Mor Z (F (g.term c.A c.G))) :
    g.After F c v ↔ g.After (F.seq G) c (fun t => G.map (v t)) := by
  have row (j : Finset α) (t : Hue d) :
      Raster.Row (g.entry F c) v j t ↔
      Raster.Row (g.entry (F.seq G) c) (fun s => G.map (v s)) j t := by
    unfold Raster.Row
    refine Iff.trans ⟨congrArg G.map, fun h => faith h⟩ ?_
    rw [G.map_add,G.map_zero,G.map_sum]
    simp only [G.map_seq,entry,AF.seq_map]
  constructor
  · exact fun k => ⟨fun _ _ e => congrArg G.map (k.reads e),
      fun j z t h => (row j t).mp (k.row j z t h)⟩
  · exact fun k => ⟨fun _ _ e => faith (k.reads e),
      fun j z t h => (row j t).mpr (k.row j z t h)⟩

public theorem reflect_gram (faith : G.Faithful)
    {B : Finset α} (o : Gram.Observed (w := w) g (F.seq G) B) :
    Gram.Observed (w := w) g F B := by
  have solve {c : Cell α} (hc : c.Fits B) {Z} (f : Mor Z (F (w.v c))) :
      g.After F c (fun t => f ≫ₐ F.map (g.coeff c t)) := by
    apply (map_test g F G faith c _).mpr
    simp only [G.map_seq]
    exact o.solve hc (G.map f)
  refine ⟨solve, ?_⟩
  intro c hc Z v hv
  obtain ⟨p,h,-⟩ := o.factor hc _ ((map_test g F G faith c _).mp hv)
  let e : (∀ j : c.G, Option (Fin (d j))) → Hue d :=
    fun i j => if h : j ∈ c.G then i ⟨j,h⟩ else none
  refine descend G faith _ v ?_ h e ?_
  · intro W a b eq
    apply faith
    refine (o.factor hc _ (o.solve hc (G.map b))).unique ?_ (fun t => rfl)
    intro t
    rw [AF.seq_map,← G.map_seq,← G.map_seq,eq]
  · intro t
    have sub (j) (z : j ∈ c.G) : e (fun i => t i) j = t j := dite_eq_left z
    refine ⟨fun i => t i, ?_, hv.reads sub⟩
    simpa only [Mor.aid_seq] using (solve hc (aid _)).reads sub

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
