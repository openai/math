module

public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsBadge
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Ambient kernels for a quotient book
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac


variable {K : Ac.{0}} [Tensor K] {S T : WireSys K}

def corank {X : K} (p : S.pred X) : ℝ :=
  S.mass X - rk p

structure PageLaw (b : Book K Badge) (S : WireSys K) (W : Badges)
    (q : ∀ A, S.pred (b.v A)) : Prop where
  empty : q ∅ = ⊥
  mul {A B C} : CatWords A B C → C ⊆ W →
    S.map (b.mul A B C) (S.ten.cyl _ (q A)) ≤ q C
  sep {A B C : Badges} : CatWords A B C → C ⊆ W → Disjoint A.slots B.slots →
    corank (q C) = corank (q A) * corank (q B)

namespace PageLaw

variable {b : Book K Badge} {W : Badges} {q : ∀ A, S.pred (b.v A)}

theorem mul' (h : PageLaw b S W q) (hb : b.Valid W)
    {A B C} (i : CatWords A B C) (j : C ⊆ W) :
    S.map (b.mul A B C) (S.ten.lcyl _ (q B)) ≤ q C := by
  unfold TensorPP.lcyl
  rw [← S.map_seq, ← hb.braid i.symm j]
  exact h.mul i.symm j


theorem emb (h : PageLaw b S W q) (e : S.Emb T) :
    PageLaw b T W (fun A => e (q A)) where
  empty := by rw [h.empty, e.app_bot]
  mul i j := by
    rw [← e.app_cyl, ← e.app_map, e.app_le_app]
    exact h.mul i j
  sep i j d := by
    simp only [corank, ← e.mass_eq, e.rk_app]
    exact h.sep i j d

end PageLaw
end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
