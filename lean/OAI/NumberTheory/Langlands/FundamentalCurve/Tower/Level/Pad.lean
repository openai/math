module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Page
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic

/-!
# Padding pages
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable {X Y : L.Spool}
variable {P : Page X} {A : L.H.B} {j : Wrap A Y}

omit [SecondCountableTopology T.K] in
public lemma Wrap.rank (j : Wrap A Y) : Bundle.rank A = Y.h.rank :=
  L.H.rank_iso j

public lemma gen_tensor {R : Arith} {X Y V W : R.B} (f : Mor X Y) (g : Mor V W) :
    R.gen.map (f ⊗ₐ g) = R.gen.map f ⊗ₐ R.gen.map g :=
  Bundle.map_tensor X V Y W f g

namespace Page

@[expose] public def pad (P : Page X) (j : Wrap A Y) : Page (X.tensor Y) where
  base := P.base ⊗ₒ A
  slot z := P.slot z ⊗ₒ A
  eval z := P.eval z ▷ₐ A
  frame z := (P.frame z).tensor j

omit [SecondCountableTopology T.K] in
public lemma plot_pad (P : Page X) (j : Wrap A Y) (z) :
    (P.pad j).plot z = P.plot z ⊗ₐ j.hom := by
  change L.H.gen.map (P.eval z ▷ₐ A) ≫ₐ (P.frame z).hom ⊗ₐ j.hom = _
  rw [gen_tensor, AF.map_aid, tMap_seq_tMap, Mor.aid_seq]; rfl

variable [L.BenchKit]

public lemma Peak.pad {F U Ω S c} (h : P.Peak F U Ω S c) (hj : j.Strict) (hy : Y.h.rank = 1) :
    (P.pad j).Peak F U Ω S c where
  strict z := Bundle.StrictIso.tensor (h.strict z) hj
  payment := h.payment
  view := by
    obtain ⟨Z,q,t,hq,ht,e⟩ := h.view
    refine ⟨Z.tensor Y,q ⊗ₐ j.hom,_,hq.tensor (Bundle.StrictIso.hom hj),
      ht.wr hy,fun z => ?_⟩
    erw [plot_pad, e, tMap_seq_tMap, Mor.seq_aid]

public lemma Pit.pad {U Ω r} (h : P.Pit U Ω r) (hj : j.Strict) (hy : Y.h.rank = 1) :
    (P.pad j).Pit U Ω r := by
  obtain ⟨Z,V,q,t,hz,hq,ht,g⟩ := h
  refine ⟨Z.tensor Y,V.tensor Y,q ⊗ₐ j.inv,_,?_,hq.tensor (Bundle.StrictIso.inv hj),
    ht.wr Y,?_⟩
  · have e : (Z.tensor Y).h.rank = Z.h.rank * Y.h.rank := L.H.rank_tensor ..
    rwa [e, hy, mul_one]
  · have e (z) : q ⊗ₐ j.inv ≫ₐ (P.pad j).plot z ≫ₐ t z ▷ₐ Y.gen =
        (q ≫ₐ P.plot z ≫ₐ t z) ▷ₐ Y.gen := by
      erw [plot_pad,tMap_seq_tMap,tMap_seq_tMap,Mor.seq_aid,j.inv_hom]
    erw [funext e]
    exact g.wr hy

end Page
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
