module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Audit
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.BUP.Send

/-!
# Knot on a mix as a joint-limit target
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Court
open DG _root_.CategoryTheory Lab Venue

variable {ι I : Type} {U : UFrame I}

lemma rep_via {C D : I → DGCat.{0}} [∀ i, Stable (C i)] [∀ i, Stable (D i)]
    {K : BUP U C} {L : BUP U D} {f : ∀ i, C i ⟶ D i} {F}
    (via : K.Via L id f F) (x : K.pre.Obj) :
    ∃ y : L.pre.Obj, (∀ i, Nonempty ((f i).obj (x.1 i) ≅ y.1 i)) ∧
      Nonempty (F.obj (K.ob x) ≅ L.ob y) := by
  have t := via
  obtain ⟨G,h,-⟩ := t
  have g (i) : Nonempty ((f i).obj (x.1 i) ≅ (G.obj x).1 i) := by
    refine ⟨((f i).h.mapIso ((K.eval i).hArr.app x).symm) ≪≫
      (DMap.objComp (K.small i) (f i) x).symm ≪≫ ?_⟩
    have e : G ≫ L.small i = K.small i ≫ f i := h i
    rw [← e]
    exact DMap.objComp _ _ _ ≪≫ (L.eval i).hArr.app _
  exact ⟨_,g,via.obj x _ g⟩

variable {L : Lab ι}

def seat (V : Venue L) (z : ι → ℂ) (q : V.C.Obj → ℂ) : Knot where
  C := V.C
  price := V.P.price z
  pay := q

private theorem swapPrice {C : DGCat.{0}} [Stable C]
    {P Q : Price C.triCat} (e : P = Q)
    {k : ℝ} {x : C.Obj} {q : C.Obj → ℂ} {T : Knot} {y : T.C.Obj}
    (m : Knot.Match k { C, price := P, pay := q } x T y) :
    Knot.Match k { C, price := Q, pay := q } x T y := by subst Q; exact m

lemma matchesGood {S T : Knot} {k : ℝ} {x : S.C.Obj} {y : T.C.Obj}
    (m : Knot.Match k S x T y) : S.Good k ∧ T.Good k := by
  induction m with
  | step g h => exact ⟨g,h⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ⟨ih.1,jh.2⟩

theorem seat_joint [BookLaw] [Price.InitialAPI] {V : I → Venue L}
    {q : ∀ i, (V i).C.Obj → ℂ} (crew : Crew U V)
    (sum : (Catalog.family U V).bup.Summable q)
    {z k} (hz : z ∈ L.tube)
    (w : (Catalog.family U V).bup.pre.Obj)
    {T : Knot} {y : T.C.Obj} {x : ∀ i, (V i).C.Obj}
    (e : ∀ i, Nonempty (x i ≅ w.1 i))
    (m : Knot.Match k (seat (mix U V) z (pool U V q))
      ((Catalog.family U V).bup.ob w) T y) :
    Knot.Joint U k (fun i => seat (V i) z (q i)) x T y := by
  have b := crew.stock.inPrint
  refine ⟨_, b.family_matches hz, pool U V q, ?_, sum.tendsto b.valid,
    w, e, swapPrice (b.family_price hz) m⟩
  exact (matchesGood (swapPrice (b.family_price hz) m)).1

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Court
