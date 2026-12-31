module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rivet
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Oar
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
## Composing loaded edges
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace LatticeModifications.PIT.Rivet

open _root_.CategoryTheory DG Bench Thread Filter
open scoped Ac

variable {I D : Type} [AddCommGroup D]
    {M : Machine I} {H : Hedge M} {eff : D → Prop}
    {C : Type*} [Category* C]
    {y : (H.grove.seeds eff).Rep C}
    (o : H.Open) (x : (H.grove.seeds eff).Obj)
    {a b c d : H.thread}

lemma stitch (r : Rivet y)
    {f : Arr a b} {g : Arr b c} {l : Arr a c} (hf hg hl)
    (e : ∀ᶠ i in H.st.U.f, f i ≫ₐ g i = l i) :
    y.map (o.load x a b f hf) ≫ y.map (o.load x b c g hg) =
      y.map (o.load x a c l hl) := by
  refine r.seq (e.mono fun i h => ?_)
  let z (t : H.thread) := (H.attach x.1 t).1.atom i
  exact (Ent.ofEq_seq (x := z a) (y := z b) (z := z c)
    (M.R i) (M.bench i).A rfl rfl
    ((M.bench i).A.wl _ (f i)) ((M.bench i).A.wl _ (g i))).trans
    (congrArg _ (((M.bench i).A.wl_seq _ (f i) (g i)).symm.trans (congrArg _ h)))

lemma stitch_square (r : Rivet y)
    {f : Arr a b} {g : Arr b c} {n : Arr a d} {p : Arr d c} (hf hg hn hp)
    (e : ∀ᶠ i in H.st.U.f, f i ≫ₐ g i = n i ≫ₐ p i) :
    y.map (o.load x a b f hf) ≫ y.map (o.load x b c g hg) =
      y.map (o.load x a d n hn) ≫ y.map (o.load x d c p hp) := by
  let l := thenDo n p
  have hl : Supported H.region l :=
    (hn.and hp).mono fun _ h => h.1.seq h.2
  exact (r.stitch o x hf hg hl e).trans
    (r.stitch o x hn hp hl (Eventually.of_forall fun _ => rfl)).symm

end LatticeModifications.PIT.Rivet
end OAI.NumberTheory.Langlands
