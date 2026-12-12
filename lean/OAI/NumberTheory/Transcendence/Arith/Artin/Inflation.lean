module

public import OAI.NumberTheory.Transcendence.Arith.Artin.CoindCharacter

/-!
# Inflation of inductions

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k] [CharZero k]
  {G Q : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]

omit [IsTopologicalGroup G] in
lemma character_coindInflate (A : Artin k G) (b : G →* Q)
    (hb : Function.Surjective b) (bc : Continuous b) (bo : IsOpenMap b)
    (hk : b.ker ≤ A.ρ.ker) :
    ((A.coind b bo).comp b bc).character = A.character := by
  let B := A.descend b hb bo hk
  have h : B.comp b bc = A := descend_comp ..
  rw [← h]
  ext
  rw [character_comp, character_comp, character_coind_comp_of_surjective _ _ _ _ hb]


variable [CompactSpace G]
  {H P : Type} [Group H] [TopologicalSpace H]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]

/-- A base change identity. Given a commutative square
```
       a
    H --> P
  f |     | g
    G --> Q
       b
```
of suitable groups, if a,b are surjective and f maps ker(a) onto ker(b),
then induction along g pulls back to induction along f.
-/
theorem character_inflation (W : Artin k P) (f : H →* G) (g : P →* Q)
    (a : H →* P) (b : G →* Q)
    (fc : Continuous f) (fo : IsOpenMap f)
    (gc : Continuous g) (go : IsOpenMap g)
    (ac : Continuous a) (ao : IsOpenMap a)
    (bc : Continuous b) (bo : IsOpenMap b)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (he : b.comp f = g.comp a) (hk : b.ker ≤ a.ker.map f) :
    ((W.comp a ac).coind f fo).character =
      ((W.coind g go).comp b bc).character := by
  let A := (W.comp a ac).coind f fo
  have h : b.ker ≤ A.ρ.ker := by
    apply le_ker_coind
    refine hk.trans (Subgroup.map_mono ?_)
    intro t ht
    change W.ρ (a t) = 1
    rw [show a t = 1 from ht, map_one]
  change A.character = _
  rw [← character_coindInflate A b hb bc bo h]
  have eq : (A.coind b bo).character = (W.coind g go).character := by
    rw [← character_coind_congr g go gc
      (character_coind_comp_of_surjective W a ao ac ha)]
    unfold A
    rw [character_coind_trans _ _ _ fc _ _ bc, character_coind_trans _ _ _ ac _ _ gc]
    congr 2
  exact funext fun x => congrFun eq _

end Artin

end OAI.NumberTheory.Transcendence
