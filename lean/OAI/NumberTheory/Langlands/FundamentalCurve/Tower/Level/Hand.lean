module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Pad
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Page.Rise

/-!
# Passing high and low comparisons
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable {X Y : L.Spool}
open ED
@[expose] public section

structure Hand (P : Page X) (Q : Page Y) : Prop where
  peak {F U Ω S c} : P.Peak F U Ω S c → Q.Peak F U Ω S c
  pit {U Ω r} : P.Pit U Ω r → Q.Pit U Ω r

lemma Hand.trans {P : Page X} {Q : Page Y} {Z} {R : Page Z}
    (h : Hand P Q) (k : Hand Q R) : Hand P R :=
  ⟨fun p => k.peak (h.peak p),fun p => k.pit (h.pit p)⟩

variable [L.BenchKit]

lemma Hand.pad {A} (P : Page X) {j : Wrap A Y}
    (hj : j.Strict) (hy : Y.h.rank = 1) : Hand P (P.pad j) :=
  ⟨fun p => p.pad hj hy,fun p => p.pad hj hy⟩


lemma Hand.iso {P Q : Page X} (u : IsoA Q.base P.base)
    (v : ∀ z, IsoA (Q.slot z) (P.slot z))
    (h : ∀ z, Fits u (v z) (Q.eval z) (P.eval z))
    (e : ∀ z, Q.frame z = (L.H.gen.iso (v z)).trans (P.frame z)) :
    Hand P Q := by
  have a : Q.Rises P := Page.rises_iso u v h (fun z => by rw [e]; rfl)
  have b : P.Rises Q := Page.rises_iso u.symm (fun z => (v z).symm)
    (fun z => (h z).symm) (fun z => by
      rw [e,IsoA.trans_hom,← Mor.seq_assoc]
      erw [(L.H.gen.iso (v z)).inv_hom,Mor.aid_seq])
  exact ⟨fun p => a.peak p, fun p => b.pit p⟩

variable {d d' : Type} [Fintype d] [Fintype d']
variable [Division] [Algebra K0 B.k]

lemma Hand.split {s : Scene d X} {q : Scene d' (X.tensor Y)}
    {W : Width d} {U : Width d'} {A} {j : Wrap A Y}
    (hj : j.Strict) (hy : Y.h.rank = 1)
    {a : IsoA (q.tape U) (s.tape W ⊗ₒ A)}
    {b : IsoA (q.cap U) (s.cap W ⊗ₒ A)}
    {c : ∀ z, IsoA (q.air.slot z U) (s.air.slot z W ⊗ₒ A)}
    (hf : Fits a b (q.fix U) (s.fix W ▷ₐ A))
    (hv : ∀ z, Fits a (c z) (q.varEval z U) (s.varEval z W ▷ₐ A))
    (he : ∀ z, (q.air.g z).e U =
      (L.H.gen.iso (c z)).trans (((s.air.g z).e W).tensor j)) :
    Hand (s.page W) (q.page U) := by
  obtain ⟨n,hn⟩ := (wing_enter _).fits ((wing_enter _).whisker A) hf
  refine (Hand.pad _ hj hy).trans (Hand.iso n c (fun z => ?_) he)
  have e := hn.seq (hv z)
  rw [tMap_seq_tMap,Mor.aid_seq] at e
  exact e

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
