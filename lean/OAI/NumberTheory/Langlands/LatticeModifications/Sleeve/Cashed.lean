module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Diamond
public import OAI.NumberTheory.Langlands.CubeGap
import OAI.NumberTheory.Langlands.LatticeModifications.SparkGap

/-!
# Closing a cubical demand
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open LongBridge
variable {n : ℕ}

section Base
variable {C : Ac} [Abel C] (X : Vtx n → C)
    (e : ∀ s t, Edge s t → Mor (X s) (X t))


lemma closed (k)
    (h : ∀ s t u v i j i' j', e s t i ≫ₐ e t v j = e s u i' ≫ₐ e u v j') :
    supply X e (fun _ => ⊤) (fun _ => ⊥) k ≤ demand X e (fun _ => ⊤) (fun _ => ⊥) k := by
  cases k with
  | zero => simp [supply, layerCut]
  | succ k =>
    have z : diff X e k ≫ₐ diff X e (k+1) = 0 :=
      Fire.sq_layer e k (fun _ _ _ _ _ _ => h ..)
    simpa [supply, demand, layerCut,Mor.range_le_ker_iff] using z

end Base

variable {I : Type} {M : Machine I} {p : Lamps M} {U : UFrame I} [Serre.Available.{0}]
    {a : Vtx n → Batch M.N}

/-- Through ready vaults paying tapes on a diamond cube. -/
lemma cashed (v : Vtx n → Vault p) (f : ∀ s t, Edge s t → Tape M (a s) (a t))
    (r : ∀ s, Ready U (v s) (a s)) (pays : ∀ s t i, (v s).Earns (v t) U (f s t i))
    (h : ∀ᶠ i in U.f, ∀ s t u v g k g' k',
      ((f s t g).val i).seq ((f t v k).val i) =
        ((f s u g').val i).seq ((f u v k').val i))
    (k) :
    let X s := (v s).cash U (a s)
    let e s t i := (v s).map (v t) U (f s t i)
    supply X e (fun _ => ⊤) (fun _ => ⊥) k ≤ demand X e (fun _ => ⊤) (fun _ => ⊥) k :=
  closed _ _ k fun s t u w i j i' j' =>
    diamond (r s) (r t) (r u) (r w) (pays s t i) (pays t w j)
      (pays s u i') (pays u w j') (h.mono fun _ hh => hh s t u w i j i' j')
