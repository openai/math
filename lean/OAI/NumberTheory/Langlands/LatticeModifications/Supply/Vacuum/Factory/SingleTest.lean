module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Factory

/-!
# Single insertion on plain words
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


namespace Factory
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert

variable {N : Ac.{0}} [Tensor N] {T : Tray} {F : Face}
  {r : RateCard} {w : Weave N Badge} {c : Cost N} {j : Job}
variable {A X B Y C : Tokens} {m n : Marker}


variable (h : Factory T F r w c j)
include h

lemma trim_plain (a : TestWord F T.kit j.R A m) (b : TestWord F T.kit j.R B n)
    (d : Disjoint A B) (e : T.kit.Before B m.word)
    (p : A.Plain) (q : B.Plain) (g : Margin F j.d B) :
    Single c ((T.weaveBook w).mul A B (A ∪ B))
      (some (j.η * r.scale.unit n)) (j.e * r.scale.unit m) := by
  have u := a.union b.toBox d e
  have old : Single _ _ _ _ := fun {_ _} => h.swivel.trim _ _ (h.multi a p) (h.multi b q) (T.base_disjoint d)
    (lags a p b.fits q e) (by rw [←Tray.base_union]; exact h.up u (p.union q)) (h.fat b q g)
  rw [h.unit a p,h.unit b q,←Tray.base_union] at old
  intro _ _; exact (h.stock.wrap h.names ⟨d,rfl⟩ u.valid (p.union q)).single h.meter old

lemma single_plain [RotorKit.{0,0}] (a : TestWord F T.kit j.R A m) (b : Box F T.kit j.R B)
    (d : Disjoint A B) (e : T.kit.Before B m.word) (p : A.Plain) (q : B.Plain) :
    Single c ((T.weaveBook w).mul A B (A ∪ B)) none (j.e * r.scale.unit m) := by
  intro _ _
  exact (h.push (a.mono j.small) (a.union b d e) ⟨d,rfl⟩ (.inr (p.union q))).single h.meter

end Factory


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
