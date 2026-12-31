module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Bracket
public import OAI.NumberTheory.Langlands.CubeGap
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Banner

/-!
# Redeeming cubes of buyer arrows
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Peak Rees Wall

variable {r : Roster} {S : Shape r}
    {I : Type} {M : Machine I} {x y : Pod S M} {v : Arena S M}

variable {H : Heart} {K : Type} (B : Bourse x y H K) (p : Duo x y v) (P : High v)
    {n : ℕ}

/-- Open and earning cube, exact at the given aperture. -/
structure Receipt (h : ℚ) (a : Vtx n → Bracket x y)
    (e : ∀ s t, Edge s t → Lots (a s) (a t)) : Prop where
  valid (t) : (a t).Open p h
  earns (s t ε) : B.Earns p P h (a s) (a t) (e s t ε)
  ks (k : ℕ) :
    let X t := (B.delta h).obj (a t)
    let f s t (ε : Edge s t) := (B.delta h).map (e s t ε)
    demand X f (fun _ => ⊤) (fun _ => ⊥) k = supply X f (fun _ => ⊤) (fun _ => ⊥) k


variable {B p P}

lemma Receipt.by_transfer [Serre.Available.{0}] {R : Crown v} (vld : B.Valid p P R)
    {h : ℚ} (pos : 0 < h) {a : Vtx n → Bracket x y}
    {e : ∀ s t, Edge s t → Lots (a s) (a t)}
    (valid : ∀ t, (a t).Open p h)
    (earns : ∀ s t ε, B.Earns p P h (a s) (a t) (e s t ε))
    (closed : ∀ k,
      let X t := B.base.obj (a t)
      let f s t ε := B.base.map (e s t ε)
      supply X f (fun _ => ⊤) (fun _ => ⊥) k ≤ demand X f (fun _ => ⊤) (fun _ => ⊥) k)
    (clear : ∀ k,
      let q t := Bracket.upper p (a t) h
      let X t := R.obj (q t)
      let f s t ε := R.map (q s) (q t) (Bracket.amplify v (e s t ε))
      demand X f (fun _ => ⊤) (fun _ => ⊥) k ≤ supply X f (fun _ => ⊤) (fun _ => ⊥) k) :
    Receipt B p P h a e := by
  refine ⟨valid,earns,fun k => ?_⟩
  let w t : Bracket.Log p h := ⟨a t, valid t⟩
  let g s t ε : B.Edge p P h (w s) (w t) := ⟨e s t ε,earns s t ε⟩
  let j : Rees.Window h := ⟨h,pos,le_rfl⟩
  exact le_antisymm (vld.clear j g k (closed k) (clear k))
    ((vld.covers j).closed g k (closed k))
