module
public import OAI.NumberTheory.Langlands.Reservoir.Aqueduct

/-! Naturality in width calculations. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir.Fed
open Depths DG _root_.CategoryTheory

variable {I : Type} {U : UFrame I} {P : I → Cloud} {w : Width}
  [Serre.Available.{0}] [Brew] [∀ i, QLinear (P i).C] [Db.Law]
  {E : DGCat.{0}} [Stable E] {Q : Price E.triCat}
  {m : Feed U P w E} {p : ℝ} {z : ℂ} (s : Fed m Q p z)
  {d : ℝ} (k : d ≤ w) {X Y : (U.brew P).N}
  {T V : E.Obj} {q : m.top X ⟶ T} {r : m.top Y ⟶ V}
  (h : Flows m Q d X q) (i : Flows m Q d Y r)

def lip := (s.short k h).choose

theorem lip_eq : q ≫ (s.lip k h).hom =
    (s.streamIso X).hom ≫ s.L.h.map (shorten U P w k X) :=
  (s.short k h).choose_spec

theorem lip_nat (f : U.Shaft P X Y) (g : T ⟶ V)
    (e : m.valve X Y f ≫ r = q ≫ g) :
    g ≫ (s.lip k i).hom =
      (s.lip k h).hom ≫ s.L.h.map (tipMap U P w k X Y f) := by
  have c := h
  obtain ⟨_, _, t⟩ := c
  refine (t p (s.band.self_of_nhds X)).cancel (s.sent _) ?_
  erw [← Category.assoc, ← e, Category.assoc, lip_eq, ← Category.assoc, stream_nat,
    ← Category.assoc q, lip_eq, Category.assoc, Category.assoc, ← Functor.map_comp,
    shorten_nat, s.L.h.map_comp]

end OAI.NumberTheory.Langlands.Reservoir.Fed
