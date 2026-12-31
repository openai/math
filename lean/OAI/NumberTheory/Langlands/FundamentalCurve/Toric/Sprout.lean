module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ReefDFT.ReefJet

/-!
# Stream and spray matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric



namespace Sprout

open OC Filter ReefDFT
open ArithmeticIntersections.Toric (DyadRoot)

variable {s : Scale} {B : Base} (r : Realization s B) {F : LField}

structure Source (O X : Wire s) (M : Mat O.space X.space F) (U : Sb (r.obj X).gen) : Prop where
  ok : M.Admissible
  reach : (r.map O X M).range = U

structure Sink (X O : Wire s) (M : Mat X.space O.space F) (U : Sb (r.obj X).gen) : Prop where
  ok : M.Admissible
  catch' : (r.map X O M).ker = U

variable [RawAPI] [B.Valid]

lemma source_id (F : LField) (X : Wire s) : Source (F := F) r X X (.id _) ⊤ :=
  ⟨(gLect r F).ok_id _, by rw [(r.good F).id, Mor.range_aid]⟩

variable {z : DyadRoot} {t a : ℝ}

lemma source_pkt (hz : DyadRoot.Over z F) (ht : 0 ≤ t) (h : t ≤ a) :
    Source r (bin s t) (bin s a) (rise s a t (unitAt F z))
      ((axes r a).pkt (.ofDyad z) t) :=
  ⟨(rise_paid s (ht.trans h) ht le_rfl fun v => hz.abv_eval' v.abv).adm,
    rise_range r hz ht h⟩

omit [B.Valid] in
lemma sink_pkt (a : ℝ) (hz : DyadRoot.Over z F) (ht : 0 ≤ t) :
    Sink r (bin s a) (bin s (a-t)) (linM s a (a-t) (1,unitAt F z) t)
      ((axes r a).pkt (.ofDyad z) t) :=
  ⟨(fair_lin _).adm, by rw [pkt_jet r (F := F) (by simpa), xy_dyad, jet, max_eq_left ht]⟩


variable {r} {X O Y P : Wire s} {U : Sb (r.obj X).gen} {V : Sb (r.obj Y).gen}
  {M : Mat O.space X.space F} {N : Mat Y.space P.space F}

omit [B.Valid] in
lemma Source.tensor {M' : Mat P.space Y.space F}
    (h : Source r O X M U) (k : Source r P Y M' V) :
    Source r (O.pair P) (X.pair Y) (M.tensor M') (U.tensor V) :=
  ⟨(RawAPI.admission s F).tensor h.ok k.ok,
    by rw [tensor_map r F O X P Y h.ok k.ok, Mor.range_tensor, h.reach, k.reach]⟩

lemma Sink.left (X : Wire s) (k : Sink r Y P N V) :
    Sink r (Y.pair X) (P.pair X) (N.tensor (.id _)) (V.tensor ⊤) :=
  ⟨(RawAPI.admission s F).tensor k.ok ((gLect r F).ok_id _),
    by rw [← k.catch']; exact (gView r F).ker_lft Y P X k.ok⟩

lemma Sink.right (X : Wire s) (k : Sink r Y P N V) :
    Sink r (X.pair Y) (X.pair P) ((Mat.id _).tensor N) (Sb.tensor ⊤ V) :=
  ⟨(RawAPI.admission s F).tensor ((gLect r F).ok_id _) k.ok,
    by rw [← k.catch']; exact (gView r F).ker_rgt X Y P k.ok⟩


lemma connect (h : Source r O X M U) (k : Sink r Y P N V)
    {T : Mat X.space Y.space F} (ok : T.Admissible)
    (vanish : ∀ᶠ i in s.U, (M.seq T).seq N i = 0) :
    (r.map X Y T).push U ≤ V := by
  rw [← h.reach, ← k.catch', ← Mor.range_seq, Mor.range_le_ker_iff,
    ← (r.good F).seq h.ok ok]
  exact (gLect r F).comp_zero O Y P ((RawAPI.admission s F).seq h.ok ok) k.ok vanish

end Sprout
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
