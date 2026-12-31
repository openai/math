module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry

/-!
# Ordinary page rank
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TokensMS

open Dust Supply
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {g : Foundry B S} {W : WireSys B.N}
  {s : g.Shop} {x : Tailor W}

private theorem weight (x : Tailor W) (X : B.N.op) :
    W.op.mass X = x.a.B.rank (x.wire X) := by
  obtain ⟨v⟩ := x.a.nonempty
  have e := (x.special v).rk_sp (⊤ : W.op.pred X)
  rw [(x.special v).sp_top] at e
  exact e.symm.trans (((x.port v).mass_eq X).trans (x.a.rank v _))

private theorem readout (v : x.a.View) {X : B.N} (p : W.pred X) (R : B.N.op)
    (Q : Slice (x.wire (X.op ⊗ₒ R))) (s : Q.Split)
    (h : (x.port v).tag (((x.a.eye v).eval.map Q.down).ker) =
      (x.special v).sp (W.op.ten.cyl R (W.toOp X p))) :
    x.a.B.rank Q.v = rk p * x.a.B.rank (x.wire R) := by
  have epi : ((x.a.eye v).eval.map Q.down).Epic := by
    apply Mor.Epic.of_seq (f := (x.a.eye v).eval.map Q.up)
    rw [← AF.map_seq, s, AF.map_aid]
    exact (Mor.IsIso.aid _).epic
  have a := (len _).ker_add_rk ((x.a.eye v).eval.map Q.down)
  rw [Length.rk_epic _ epi, Bench.Eye.len_eval, Bench.Eye.len_eval,
    show (x.a.eye v).scale = 1 from x.a.scale v, one_mul, one_mul,
    ← weight x, WireSys.mass_tensor, WireSys.mass_op] at a
  have b := congrArg rk h
  rw [Porthole.rk_tag, show (x.port v).W = 1 from x.a.w v, div_one,
    WireSys.Spec.rk_sp, WireSys.rk_cyl, WireSys.rk_toOp] at b
  rw [sub_mul] at b
  rw [← weight x]
  apply add_left_cancel
  exact a.trans (by rw [b, sub_add_cancel])

/-- Ordinary rank, thus also viewer length, is the predicate rank
times the prescribed ribbon factor. -/
public theorem padded (ready : g.Ready) (key : x.Key s)
    {r : (B.script S W).Record} (sound : r.Sound) {A : Badges} (sub : A ⊆ r.tray.badges) :
    x.a.B.rank ((s.chart x r).book.v A) =
      W.len (r.plan (A.withZoom r.tray.badgeZoom)) *
        (B.fuel S).ribbon (A.withZoom r.tray.badgeZoom) := by
  obtain ⟨v⟩ := x.a.nonempty
  exact (readout v (r.plan _) (g.ribbon.v (A.withZoom r.tray.badgeZoom))
    ((s.chart x r).base A)
    ((key.shiny.valid r sound).quotient.split sub) (key.ker v r A sound sub)).trans
      (congrArg _ ((key.shiny.rank _).trans (ready.calibration _)))


end OAI.NumberTheory.Langlands.LatticeModifications.TokensMS
