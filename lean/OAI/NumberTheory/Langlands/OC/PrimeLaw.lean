module

public import OAI.NumberTheory.Langlands.OC.PrimeAct.PrimeGlue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.OC.PrimeAct.PrimeInc
import OAI.NumberTheory.Langlands.OC.OrdinaryLands
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TwistShow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf.ResEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResTensor
import OAI.NumberTheory.Langlands.OC.Mat.BudgetMap

/-!
Compatibility with global matrices after tensoring with a sector projector.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open CategoryTheory.Langlands

open scoped Ac
open ArithmeticIntersections


theorem exists_seeking {R : Arith} [R.GroupingKit] [R.SlopeTensor] {ι : Type}
    {u : R.Place} [u.Central] {v : ι → R.Place} [∀ i, (v i).Central]
    (h : u.Groups v) {e : u.Eval} {i : ι} (hp : e.Picks (v i)) :
    ∃ a : Mor (u.atL (tUnit _)) (u.atL (tUnit _)), e.Seeks a ∧
      ∀ (X Y : R.B) (f g : Mor (u.atL X) (u.atL Y)),
        u.resL (v i) f = u.resL (v i) g → a ⊗ₐ f = a ⊗ₐ g := by
  let b := (h.sector i).extendF (aid ((v i).formalF (tUnit _)))
  refine ⟨u.toL b, ⟨b, rfl, (h.sector i).pos_unit_extendF hp⟩, ?_⟩
  intro X Y f g k
  apply h.resL_ext
  intro j
  rw [(h.sector j).resL_tensor, (h.sector j).resL_tensor]
  by_cases hij : i = j
  · subst j; rw [k]
  · have z : u.resL (v j) (u.toL b) = 0 := by
      unfold b
      rw [(h.sector j).resL_toL,
        (h.sector i).resF_extendF_of_coprime (h.sector j) (h.coprime hij)]
      exact (bd _).map_zero ..
    rw [z, zero_tMap, zero_tMap]

namespace PrimeAct

variable {T : PlaceTower} {p : Nat.Primes} {n m : ℕ} {s : Scale} {B : Base}

variable [∀ n (v : Key T p n), (v.place B).Central]
  [(B.prime p).Central] (r : Realization s B)
  {A C : Wire s} {M : Mat A.space C.space (QpBar p)}

variable [PathAPI] [AdeleBoxBound] [LocalAPI] [B.Regular]
  [B.R.GroupingKit] [B.R.SlopeTensor]

variable (T p)

theorem glue_law : (glue T p r).Law T where
  inc := glue_inc T p r
  bound A C _ h := Stage.bound T r A C h
  small _ q := picked_small q
  agreement q e h F := by
    obtain ⟨n,k⟩ := covers T F
    obtain ⟨a,ha,test⟩ := exists_seeking (groups B T p n) (i := pick q n) (h n)
    refine ⟨a,ha,fun A C M hm => test _ _ _ _ ?_⟩
    have st := Stage.of_parse r A C (Parse.exists_picked q k hm)
    have vis := (B.prime p).visible_of_inBounds (Set.mem_range_self p)
      (@Realization.lands_prime _ _ _ r F A C M hm)
    rw [((pick q n).sector B).resL_showArrow vis, st.resL (Parse.picked q k hm),
      r.loc_global _ _ _ (hm.map _), r.full.incl k hm]

end PrimeAct
end OAI.NumberTheory.Langlands.OC
