module

public import OAI.NumberTheory.Langlands.Low.Vat.VatHub
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.WireSys.Amplifier.AmpControl

/-!
The active through system can implement closing an arbitrary chart.
-/

namespace OAI.NumberTheory.Langlands.Low.Vat

open CategoryTheory.Langlands

open scoped Ac
noncomputable section

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {F : TFun N (FB C)} {S : Store.{0}} {B : ChartBook S}
    {K : PackOn B N} (M : Vat F K) {c d : ℝ} {X Y : N}

variable [DirectedStore S] (hd : 0 < d)

private lemma support {b} {g : M.W.Mat X Y} (h : M.run.stored.Supports b g) :
    (M.ctrl hd).stored.Supports b (M.W.coeff g d) := by
  intro m n e
  rw [← M.coeff_move hd,← M.coeff_move hd]
  exact congrArg (M.W.coeff · d) (h e)

private lemma restore {r t} {Z : N} {p : Sb (M.W.eval d X)} (hp : (M.ctrl hd).Supports r p)
    {g : IsoA (M.W.wire Y) (M.W.wire Z)} (hg : M.run.stored.Supports t g.hom)
    (h : Disjoint r t) :
    ((M.tap hd).ten.active.wl X (M.W.coeff g.hom d)).push ((M.tap hd).cyl Y p) =
      (M.tap hd).cyl Z p := by
  refine le_antisymm ((M.ctrl hd).apart hp (M.support hd hg) h) ?_
  have k := (M.ctrl hd).apart hp (M.support hd hg.inv) h
  refine le_trans ?_ (Mor.push_mono _ k)
  rw [← Mor.seq_push, ← Active.wl_seq, ← M.W.coeff_seq,
    IsoA.inv_hom, M.W.coeff_aid,Active.wl_aid,Mor.aid_push]

public theorem decoder (i) (X : N) :
    ∃ e : IsoA (M.W.wire (K.bat i ⊗ₒ X)) (M.W.wire X), ∀ d (hd : 0 < d) p,
      M.close hd i p = (M.W.coeff e.hom d).push ((M.hub hd).sb p) := by
  have h : M.W.rank (K.bat i) = M.W.rank (tUnit N) := by
    change rank F _ = rank F _
    rw [rank_unit,← port_rank F zero_lt_one, ← Porthole.mass_eq]
    exact (M.amp zero_lt_one).small i
  obtain ⟨u⟩ := M.W.iso_of_rank_eq h
  obtain ⟨g,hg⟩ := M.run.stored.exists_iso (S.bank_top.sdiff (B.tiny i)) u
  let v : IsoA (M.W.wire (K.bat i)) (M.W.wire (K.bat i)) := M.keyIso i (tBraid ..)
  refine ⟨(M.ticks.active.wrIso v X).trans ((M.W.wire.iso (tBraid ..)).trans
    ((M.ticks.active.wlIso X g).trans (M.W.wire.iso (tRUnit ..)))), ?_⟩
  intro d hd p
  symm
  change (M.W.coeff (M.ticks.active.wr v.hom X ≫ₐ M.W.wire.map (tBraid ..).hom ≫ₐ
    M.ticks.active.wl X g.hom ≫ₐ M.W.wire.map (tRUnit ..).hom) d).push _ = _
  simp only [M.W.coeff_seq,M.W.coeff_wire,M.coeff_wr hd,M.coeff_wl hd,Mor.seq_push]
  let T := (M.tap hd).ten
  have hp : (M.ctrl hd).Supports (B.loc i) (M.close hd i p) := (M.dance hd).support i p
  have l : (T.active.wr (M.W.coeff v.hom d) X).push ((M.hub hd).sb p) =
      T.lcyl (K.bat i) (M.close hd i p) := by
    rw [show M.W.coeff v.hom d = (M.amp hd).lever i from M.coeff_key hd i _]
    exact (M.amp hd).lever_close i p
  have k : ((M.W.eval d).map (tBraid _ _).hom).push
      (T.lcyl (K.bat i) (M.close hd i p)) = (M.tap hd).cyl (K.bat i) (M.close hd i p) :=
    T.braid_lcyl ..
  rw [l,k,M.restore hd hp hg disjoint_sdiff_self_right]
  exact T.cyl_unit _

end
end OAI.NumberTheory.Langlands.Low.Vat
