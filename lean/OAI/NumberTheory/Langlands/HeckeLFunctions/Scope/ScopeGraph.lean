module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
import OAI.NumberTheory.Langlands.AF.Formula
import OAI.NumberTheory.Langlands.MorMetric
import OAI.NumberTheory.Langlands.AF.AFProdSb

/-!
# Scope graph formulas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope

open scoped Ac
open bip

variable {C : Ac.{0}} [Tensor C] (S : Scope C)
  {X Y Z : C}

theorem graph_inj {f g : S.A X Y} :
    S.graph f = S.graph g ↔ f = g :=
  S.F.graphSb_inj

theorem graph_map (f : Mor X Y) :
    S.graph (S.i.map f) = S.sys.map (lift (aid X) f) ⊤ :=
  S.F.graphSb_map _

theorem graph_seq (f : S.A X Y) (g : S.A Y Z) :
    S.graph (f ≫ₐ g) =
      S.sys.map (lift fst (snd ≫ₐ snd))
        (S.sys.pre (lift fst (snd ≫ₐ fst)) (S.graph f) ⊓
          S.sys.pre (lift (snd ≫ₐ fst) (snd ≫ₐ snd)) (S.graph g)) :=
  S.F.graphSb_seq (S.val f) (S.val g)

theorem graph_add (f g : S.A X Y) :
    S.graph (f + g) =
      S.sys.map (lift fst ((snd ≫ₐ fst) + (snd ≫ₐ snd)))
        (S.sys.pre (lift fst (snd ≫ₐ fst)) (S.graph f) ⊓
          S.sys.pre (lift fst (snd ≫ₐ snd)) (S.graph g)) :=
  S.F.graphSb_add (S.val f) (S.val g)

def preimage (p : S.Cut (bip X Z)) (q : S.Cut (bip Y Z)) : S.Cut (bip X Y) :=
  S.sys.map fst (S.sys.pre (lift (fst ≫ₐ fst) snd) p ⊓ S.sys.pre (lift (fst ≫ₐ snd) snd) q)

theorem graph_div {f : S.A X Z} {d : S.A Y Z} {e : S.A Z Y}
    {q : S.A X Y} (h : q ≫ₐ d = f) (k : d ≫ₐ e = aid _) :
    S.graph q = S.preimage (S.graph f) (S.graph d) :=
  S.F.graphSb_div (d := S.val d) (e := S.val e) h k

theorem push_eq (f : S.A X Y) (p) :
    S.push f p = S.sys.map snd (S.graph f ⊓ S.sys.pre fst p) :=
  S.F.push_via_graph (S.val f) p

theorem pull_eq (f : S.A X Y) (p) :
    S.pull f p = S.sys.map fst (S.graph f ⊓ S.sys.pre snd p) :=
  S.F.pull_via_graph (S.val f) p

def vertical (X Y : C) : S.Cut (bip X Y) :=
  S.sys.pre fst ⊥ ⊓ S.sys.pre snd ⊤

theorem graph_inf (f : S.A X Y) :
    S.graph f ⊓ S.vertical X Y = ⊥ :=
  S.F.graphSb_inf (S.val f)

theorem graph_sup (f : S.A X Y) :
    S.graph f ⊔ S.vertical X Y = ⊤ :=
  S.F.graphSb_sup (S.val f)

theorem exists_arrow {p : S.Cut (bip X Y)}
    (h : p ⊓ S.vertical X Y = ⊥) (k : p ⊔ S.vertical X Y = ⊤) :
    ∃ f, S.graph f = p := S.F.of_complement p h k

theorem dist_graph (f g : S.A X Y) :
    dist (S.graph f) (S.graph g) = 2 * S.rank (f - g) := by
  change dist (S.F.graphSb (S.val f)) (S.F.graphSb (S.val g)) =
    2 * dist (S.val f) (S.val g)
  rw [← Mor.dist_graph, S.F.graphSb_eq, S.F.graphSb_eq]
  apply le_antisymm (Mor.dist_push_le ..)
  apply le_trans _ ((S.F.bipIso X Y).hom.dist_push_le _ _)
  rw [← Mor.seq_push, ← Mor.seq_push, IsoA.inv_hom]
  simp

theorem rank_eq (f : S.A X Y) :
    S.rank f = rk (S.push f ⊤) := by
  change (len S.D).rk (S.val f) = rk ((S.val f).push ⊤)
  rw [Mor.push_top]
  rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
