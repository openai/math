module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Yield
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Readout
public import OAI.NumberTheory.Langlands.SSQProd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-! # Biproduct certificates -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

namespace Cert

variable {k : Kit l m}
variable {X Y : m.H.Bundle}
variable (q : Cert k X)
variable (r : Cert k Y)

def denIso : IsoA q.here.den.obj ((down m).bundle q.base.den).obj :=
  q.here.denIso ((down m).exactC q.base.short)

lemma err_base (w) : q.err w = ((down m).bundle q.base.den).dNeg (-w) :=
  Bundle.dNeg_iso _ _ q.denIso _

@[instance_reducible]
def pair : Cert k (X.bip Y) :=
  ⟨bip q.wire r.wire, (q.base.prod r.base).via _ (((wc m).toAF.seq m.H.obj).bipIso q.wire r.wire)⟩

lemma pair_err (w) : (q.pair r).err w = q.err w + r.err w := by
  rw [err_base, err_base, err_base, ← Bundle.dNeg_bip]
  exact Bundle.dNeg_iso _ _
    (((down m).c.iso (q.base.prodDen r.base)).trans ((down m).c.bipIso _ _)) _

lemma pair_square :
    (q.pair r).base.obj.IsoSquare (q.base.obj.prod r.base.obj)
      (((wc m).toAF.seq m.H.obj).bipIso q.wire r.wire) (.refl _) := by
  rw [← SSQ.prod_obj]
  exact (q.base.prod r.base).via_iso _ _

lemma square_fst : (q.pair r).Square q bip.fst bip.fst := by
  have h := (q.pair_square r).hom.seq (q.base.obj.square_fst r.base.obj)
  rw [AF.bipIso_hom_fst, IsoA.refl_hom, Mor.aid_seq] at h
  exact h

lemma square_inl : q.Square (q.pair r) bip.inl bip.inl := by
  have h := (q.base.obj.square_inl r.base.obj).seq (q.pair_square r).inv
  erw [((wc m).toAF.seq m.H.obj).bipIso_inl_inv q.wire r.wire, IsoA.refl_inv, Mor.seq_aid] at h
  exact h

lemma square_snd : (q.pair r).Square r bip.snd bip.snd := by
  have h := (q.pair_square r).hom.seq (q.base.obj.square_snd r.base.obj)
  rw [AF.bipIso_hom_snd, IsoA.refl_hom, Mor.aid_seq] at h
  exact h

lemma square_inr : r.Square (q.pair r) bip.inr bip.inr := by
  have h := (q.base.obj.square_inr r.base.obj).seq (q.pair_square r).inv
  erw [((wc m).toAF.seq m.H.obj).bipIso_inr_inv q.wire r.wire, IsoA.refl_inv, Mor.seq_aid] at h
  exact h

section
variable {D : Ac} [Abel D]
variable {A B A' B' C C' : D} {a : Sq A A'} {b : Sq B B'} {c : Sq C C'}

private lemma pair_iso {s t u v} {s' t' u' v'}
    (h : c.Square a s s') (h' : c.Square b t t')
    (j : a.Square c u u') (j' : b.Square c v v')
    (e : bip.lift s t ≫ₐ bip.desc u v = aid _)
    (e' : bip.desc u v ≫ₐ bip.lift s t = aid _) :
    (bip.lift s' t').IsIso := by
  have p : c.Square (a.prod b) (bip.lift s t) (bip.lift s' t') := by
    intro x y z
    simpa using And.intro (h z) (h' z)
  have q : (a.prod b).Square c (bip.desc u v) (bip.desc u' v') := by
    exact ((a.square_fst b).seq j).add ((a.square_snd b).seq j')
  exact ⟨_, (p.seq q).uniq c.square_aid e, (q.seq p).uniq (a.prod b).square_aid e'⟩

end

variable {w u v : ℝ} {f g : Profile G} {p : Nat.Primes}

def paperPair (w) : Mor ((q.pair r).paper w).obj ((q.paper w).bip (r.paper w)).obj :=
  bip.lift ((q.pair r).paperMap q bip.fst w) ((q.pair r).paperMap r bip.snd w)

lemma paperPair_iso (hw : 0 ≤ w) : (q.paperPair r w).IsIso := by
  let e := (R.nObj.seq (tRight (t.T w).obj)).bipIso q.wire r.wire
  exact pair_iso ((q.square_fst r).paper hw) ((q.square_snd r).paper hw)
    ((q.square_inl r).paper hw) ((q.square_inr r).paper hw) e.hom_inv e.inv_hom

lemma ev_pair (hw : 0 ≤ w) (hf : l.SlotOK w f) :
    q.paperPair r w ≫ₐ bip.map (q.ev w f) (r.ev w f) =
      (q.pair r).ev w f ≫ₐ ((J w f).c.bipIso X.obj Y.obj).hom := by
  apply bip.ext_in
  · erw [Mor.seq_assoc, Mor.seq_assoc, bip.map_fst, AF.bipIso_hom_fst, paperPair, bip.lift_fst_seq]
    exact ((q.square_fst r).ev hf hw).symm
  · erw [Mor.seq_assoc, Mor.seq_assoc, bip.map_snd, AF.bipIso_hom_snd, paperPair, bip.lift_snd_seq]
    exact ((q.square_snd r).ev hf hw).symm

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
