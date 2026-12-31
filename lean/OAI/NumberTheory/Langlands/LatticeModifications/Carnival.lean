module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Headline
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Cart.CartAligned
public import OAI.NumberTheory.Langlands.RideLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Festive
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # Rank carnival -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG Calibration

lemma Studio.Valid.acoustic {ι : Type} {U : Studio ι} {L : Lab ι} {b : ℕ}
    [CanvasLaw] (v : U.Valid L b) (m : Seal.Mode) : (U.stage L).Acoustic m where
  ready := v.ready
  narrow i j := by
    obtain ⟨_,hz,h⟩ := v.tiny m Bool (fun t => if t then i else j)
      (e := 1/2) (by norm_num)
    refine ⟨_,hz,_,(h true).1, ?_⟩
    rw [show -(1/2:ℝ) + 1 = 1/2 by norm_num]
    exact (h false).2

namespace PIT.Folio.Headline

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [Serre.Available.{0}] [Db.Law]
  {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  {W : ∀ i, Stock A (M.bench i).S} {d : ∀ i, (W i).F.Scales 1}
  (l : Bench.Binding M.bench W)
  (R : Stock.Step F.U W d)
  (z : R.stock.A.Zoom (len _))
  (n : F.Liner (l.setting F.U)) (f : (n.board L m).Ready)


variable {l R z n f} {b : ℕ}
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    [AllLengths N] [PanelLitAPI N] [LocalAPI N] [Law.Calc]
    [Law.PortCriterion] [CanvasLaw] [CastLaw] [F.U.CI] [RideLaw]

set_option backward.isDefEq.lazyProjDelta false

theorem carnival (o : F.Open) (v : F.bill.Production L b)
    {p e} (h : (headline l R z n f).Billboard p e)
    (r : TFun N A) (t : ∀ i, (W i).A.Rote r)
    {k : Bench.Cart M.bench N} (a : k.Aligned l r.toAF) :
    (F.scene L).Carnival m (o.clear.cart F.eff k)
      (e.restrict (r.seq (F.U.rankedDiagT A))) := by
  let j := r.seq (F.U.rankedDiagT A)
  have aux : ∀ᶠ _i : I in F.U.f, True := .of_forall fun _ => trivial
  obtain ⟨i,-⟩ := aux.exists
  have w (x) : len _ (j x) = len N x :=
    ((F.U.rankedDiag_scales A).len_eq (r x)).trans (a.length d i x)
  have d' : (F.venue L m).Revel (len _) e := h.revel
  obtain ⟨_,c,-⟩ := h.plays
  exact {
    acoustic := v.valid.acoustic _
    regular := d'.regular.smaller j w
    lit := fun hz => lit v h r (a.length d i) t hz
    factor := fun x _ hz => w x ▸ d'.factor (j x) hz
    rides := (RideLaw.of_plays v.valid c).switch (l := j)
      (k := k.send F.U) (a.send d F.U).some
  }

end PIT.Folio.Headline
end OAI.NumberTheory.Langlands.LatticeModifications
