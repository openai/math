module

public import OAI.NumberTheory.Langlands.Low.Door.Step
import OAI.NumberTheory.Langlands.Wires.RunPort
import OAI.NumberTheory.Langlands.MapWire
import OAI.NumberTheory.Langlands.AF.AFGraph

/-! # Decoding empty arrows -/

public section

namespace OAI.NumberTheory.Langlands.Low.Door

open CategoryTheory.Langlands
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] {A : Cloud} [A.Central]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] {F : TFun A.N (FB C)}
  {d : ℝ}
  (L : Door A F) {X Y Z : A.N}

lemma decode_arrow (hd : 0 < d) {f : Mor (A.W.eval d X) (A.W.eval d Y)}
    (h : (A.R.storedAt d).Supports ⊥ f) :
    ∃ p, L.Arrow hd p f := by
  have hs : A.R.SupportsSb ⊥ ((A.W.eval d).graphSb f) := by
    intro m n hn
    have e (r) : A.R.moveSb r ((A.W.eval d).graphSb f) =
        (A.W.eval d).graphSb ((A.R.storedAt d).move r f) := by
      rw [← A.R.moveEx_arr]
      exact (A.R.moveEx r).sub_graph f
    rw [e,e, h hn]
  obtain ⟨u,k⟩ := (L.free_iff hd _).mp hs
  have v : L.Pair hd ((eval F d).prodSb (X := X) (Y := Y) ⊥ ⊤) ((A.W.eval d).prodSb ⊥ ⊤) :=
    L.inf (L.pull _ (L.bot hd _)) (L.pull _ (L.top hd _))
  obtain ⟨p,rfl⟩ := (eval F d).of_complement u
    (((L.inf k v).eq (L.bot hd _)).mp ((A.W.eval d).graphSb_inf f))
    (((L.sup k v).eq (L.top hd _)).mp ((A.W.eval d).graphSb_sup f))
  exact ⟨p,k⟩

namespace Arrow
open bip

variable {L} {hd : 0 < d} {p : Mor (win d (F X)) (win d (F Y))}
  {f : Mor (A.W.eval d X) (A.W.eval d Y)} (h : L.Arrow hd p f)
include h

private lemma eqSb (u : Mor Z X) (v : Mor Z Y) :
    L.Pair hd ((eval F d).eqSb p u v) ((A.W.eval d).eqSb f u v) :=
  L.pull _ h.pair

lemma seq_eq {q g r} (k : L.Arrow hd (X := Y) (Y := Z) q g) (l : L.Arrow hd r (f ≫ₐ g)) :
    r = p ≫ₐ q := by
  have a := ((L.inf (h.eqSb (Z := bip X (bip Y Z)) fst (snd ≫ₐ fst))
    (k.eqSb (snd ≫ₐ fst) (snd ≫ₐ snd))).le (l.eqSb fst (snd ≫ₐ snd))).mp (by
      intro w hw
      rw [Sb.mem_inf, AF.mem_eqSb, AF.mem_eqSb] at hw
      rw [AF.mem_eqSb, Mor.seq_apply, hw.1, hw.2])
  refine Mor.ext fun x => ?_
  let w := (eval F d).pair x ((eval F d).pair (p x) (q (p x)))
  have : w ∈ (eval F d).eqSb r fst (snd ≫ₐ snd) := a (by simp [w])
  simpa [w] using this

lemma add_eq {q g r} (k : L.Arrow hd q g) (l : L.Arrow hd r (f + g)) :
    r = p + q := by
  have a := ((L.inf (h.eqSb (Z := bip X (bip Y Y)) fst (snd ≫ₐ fst))
    (k.eqSb fst (snd ≫ₐ snd))).le (l.eqSb fst ((snd ≫ₐ fst) + (snd ≫ₐ snd)))).mp (by
      intro w hw
      rw [Sb.mem_inf, AF.mem_eqSb, AF.mem_eqSb] at hw
      rw [AF.mem_eqSb, Mor.add_apply, hw.1, hw.2, AF.map_add, Mor.add_apply])
  refine Mor.ext fun x => ?_
  let w := (eval F d).pair x ((eval F d).pair (p x) (q x))
  have : w ∈ (eval F d).eqSb r fst ((snd ≫ₐ fst) + (snd ≫ₐ snd)) := a (by simp [w])
  simpa [w] using this

lemma wr_eq (Z) {r} (l : L.Arrow hd r ((A.R.activeAt d).wr f Z)) :
    r = (port F hd).active.wr p Z := by
  apply (AF.graphSb_inj (F := (tRight Z).seq (eval F d).toAF)).mp
  have b : L.Pair hd (((tRight Z).seq (eval F d).toAF).graphSb r)
      (((tRight Z).seq (A.W.eval d)).graphSb ((A.R.activeAt d).wr f Z)) := by
    rw [AF.seq_graphSb,AF.seq_graphSb]
    exact l.eqSb ..
  refine Eq.trans ((b.eq (L.cyl Z h.pair)).mp ?_) ((port F hd).ten.cyl_graph ..)
  rw [← A.R.tpp_wr]
  exact ((A.R.tpp d).cyl_graph ..).symm

end Arrow
end OAI.NumberTheory.Langlands.Low.Door
