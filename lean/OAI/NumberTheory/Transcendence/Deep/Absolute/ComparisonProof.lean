module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison
public import OAI.NumberTheory.Transcendence.Deep.Et.FiniteCell
public import OAI.NumberTheory.Transcendence.Geo.Log.ComparisonSpec

/-! The period zigzag defines a comparison. -/

@[expose] public section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local Weave Piece

section

open Geo LogFam

private lemma cut_zero_hyper {J : Type*} [Category* J]
    (S : DiffSpace.SheafTheory) (X : J ⥤ DiffSpace) {T : Jᵒᵖ ⥤ Cx} (d : ℤ)
    (f : Cx.NatX (S.coeffs X).Rsections T)
    (h : f.comp ((S.coeffs X).cut d).ι.rg = 0) :
    (Eq.mpr (congrArg (fun R => Cx.NatX R T) (S.hyper_eval X)) f).comp
      ((S.cut d).ι.hyper.eval X) = 0 := h

private lemma cut_zero_logFamily {J : Type*} [Category* J] {S : LogSch}
    (X : J ⥤ LogFam S) {T : Jᵒᵖ ⥤ Cx} (d : ℤ)
    (f : Cx.NatX (coeffs X).Rsections T)
    (h : f.comp ((coeffs X).cut d).ι.rg = 0) :
    (Eq.mpr (congrArg (fun R => Cx.NatX R T) (DR_eq X)) f).comp
      (drInc X d) = 0 :=
  cut_zero_hyper DiffSpace.deRham (spaces X) d f h

private lemma cut_zero_log {K : Type} [CommRing K]
    {T : (SNC K)ᵒᵖ ⥤ Cx} (d : ℤ)
    (f : Cx.NatX (coeffs (SnPair.log (Sp K))).Rsections T)
    (h : f.comp ((coeffs (SnPair.log (Sp K))).cut d).ι.rg = 0) :
    (Eq.mpr (congrArg (fun R => Cx.NatX R T)
      ((Log_eq K).trans (DR_eq (SnPair.log (Sp K))))) f).comp
      (Loginc K d) = 0 :=
  cut_zero_logFamily (SnPair.log (Sp K)) d f h

private lemma cut_rg_zero {J : Type*} [Category* J] {S : Sites J}
    (T : TrayCoeffs S) (L : ℕ) :
    ((T.toTrunc L).cdga.cxHom.arrow.rg).comp ((T.cdga.cx.cut L).ι.rg) = 0 := by
  rw [Coeffs.Hom.rg_arrow, ← Coeffs.Hom.rg_comp, TrayCoeffs.toTrunc_cut, Coeffs.Hom.rg_zero]

private lemma map_cast_apply {J : Type*} [Category* J] {P P' Q : Series.{0} J}
    (e : P = P') (f : P'.Map Q) (L : ℕ) :
    (Eq.mpr (congrArg (fun F : Series.{0} J => F.Map Q) e) f) L =
      Eq.mpr (congrArg (fun R => Cx.NatX R (Q L)) (congrFun e L)) (f L) := by
  subst P'
  rfl

private lemma logTruncate_zero (p : ℕ) [Fact p.Prime] (L : ℕ) :
    (logTruncate p L).comp (Loginc (Qpbar p) L) = 0 := by
  change ((Eq.mpr (congrArg (fun F : Series.{0} (Sn p) => F.Map (ΩSeries p))
    (logSeries_eq p)) (snTruncate p)) L).comp (Loginc (Qpbar p) L) = 0
  rw [map_cast_apply (logSeries_eq p) (snTruncate p) L]
  exact cut_zero_log L (snTruncate p L) (cut_rg_zero (snOmega p) L)

end

attribute [local irreducible] Deligne.extend Deligne.extendMap
  TraySh.U TraySh.U.map TraySh.trunc PM.tray
  CxSh.god CxSh.Arrow.rg CxSh.Hom.rg Coeffs.Arrow.hcell

private lemma zigzag_good {q : ℕ} [Fact q.Prime]
    {D B C T : Series.{1} (Sch q)} {W : Fam q}
    {d : Actions schBC D} {b : Actions schBC B} {c : Actions schBC C}
    {t : Actions schBC T} {w : Ops W} {right : C.coh.Rel W}
    {lift : B.Map D} {truncate : B.Map T} {basic : C.Map T}
    (h : Good c.ops w right)
    (hb : Preserves c t basic) (hbq : ∀ L, (basic L).Qiso)
    (ht : Preserves b t truncate)
    (hl : Preserves b d lift) (hlq : ∀ L, (lift L).Qiso) :
    Good d.ops w (zigzag (cohMap lift) (cohMap truncate) (cohMap basic) right) :=
  ((h.across hb hbq).pre ht.morph).across hl hlq

private lemma dr_heq {J : Type*} [Category* J] {S T : LogSch}
    {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T} {u : S ⟶ T} (f : LogFam.DMap X Y u) :
    HEq f.dr f.coeffArrow.rg :=
  heq_of_eq f.dr_eq

private lemma cup_heq {J : Type*} [Category* J] {S : LogSch} (X : J ⥤ LogFam S) :
    HEq (LogFam.drCup X) (LogFam.forms X).cup.rg :=
  heq_of_eq (DiffSpace.cup_eval (LogFam.spaces X))

private lemma preserves_cast {q : ℕ} [Fact q.Prime]
    {P P' Q : Series.{0} (Sn q)} {a : Actions snBC P} {a' : Actions snBC P'}
    {b : Actions snBC Q} {f : P'.Map Q}
    (e : P = P')
    (hr : ∀ {L K : ℕ} (h : (K : ℕ∞) ≤ L) (g : GQp q), HEq (a.res h g) (a'.res h g))
    (hc : ∀ L, HEq (a.cup L) (a'.cup L))
    (h : Preserves a' b f) :
    Preserves a b (show P.Map Q from by rw [e]; exact f) := by
  subst P'
  have ea : a = a' := by
    cases a with
    | mk res cup =>
      cases a' with
      | mk res' cup' =>
        have er : @res = @res' := by
          funext L K k g
          exact eq_of_heq (hr k g)
        have ec : cup = cup' := funext fun L => eq_of_heq (hc L)
        cases er
        cases ec
        rfl
  subst a'
  exact h

private lemma logTruncate_preserves (q : ℕ) [Fact q.Prime] :
    Preserves (logAct q) (ωAct q) (logTruncate q) := by
  unfold logTruncate
  exact preserves_cast (a := logAct q) (a' := (aΩ q).rg) (b := ωAct q)
    (f := snTruncate q) (logSeries_eq q)
    (fun _ g => dr_heq (snTwist g)) (fun _ => cup_heq (snF q)) (truncC_maps q).preserves

lemma witness_good [RightOK] [Tray.Poincare.{0}] [Geo.LogComparison] (p : ℕ) [Fact p.Prime] :
    Weave.Good (dAct p).ops (periodsOps p) (Witness p) := by
  unfold Witness
  exact zigzag_good (RightOK.good p) (basic_preserves p).extend
    (fun L => Deligne.extendMap_qiso (snBasic_qiso p L))
    (logTruncate_preserves p).extend (log_preserves p) (log_qiso p Geo.LogOpen_qiso)

variable {p : ℕ} [Fact p.Prime] {L : ℕ} {i : ℤ}

lemma witness_fil [RightOK] {X : Cell (Sch p)}
    {x} (hx : x ∈ X.FD i L) : Witness p L X i x 0 := by
  obtain ⟨y,e,r⟩ := liftLog_fd hx (logTruncate p) (logTruncate_zero p L)
  refine ⟨y,e,0,?_,((RightOK.good p).func ..).zero⟩
  rw [map_zero]
  exact r.symm

section Piece

variable {J : Type*} [Category* J] (X : J ⥤ Sn p) (Y : Cell J)

lemma witness_of_piece {x : H X Y i (LogSeries p L)}
    {z : H X Y i (SSeries p L)}
    (h : map X Y i (snBasicMap p L) z = map X Y i (logTruncate p L) x)
    {a t} (ha : Reaches (cell Y X) i (send Y i X _ z) a)
    (ht : Stamp p L _ i a t) :
    Witness p L _ i (logD X Y i x) (PP.pay L t) := by
  refine ⟨send Y i X (LogSeries p L) x, liftLog_send X Y i L x,
    send Y i X (SSeries p L) z, ?_, ha.right ht⟩
  exact (send_nat Y i X (snBasicMap p L) z).trans
    ((congrArg (send Y i X _) h).trans (send_nat Y i X (logTruncate p L) x).symm)

private lemma pieceMap_cast {P P' Q : Series.{0} (Sn p)}
    (e : P = P') (f : P'.Map Q) (x : H X Y i (P L)) :
    map X Y i ((show P.Map Q from by rw [e]; exact f) L) x =
      map X Y i (f L) (cast (congrArg (fun F => (H X Y i (F L) : Type _)) e) x) := by
  subst P'
  rfl

private lemma differentialView_heq {I : Type*} [Category* I]
    (G : J ⥤ I) (S : DiffSpace.SheafTheory) (F : I ⥤ DiffSpace)
    (x : ((S.coeffs F).pre G).hcell Y i) :
    HEq (show H G Y i (S.hyper.eval F) from view G Y i (S.coeffs F) x) x :=
  HEq.rfl

private lemma trayView_input_heq {S : Sites (Sn p)}
    (A : TrayCoeffs S) (x : (A.reindex X).hcell Y i) :
    HEq (trayView X Y i A x) x :=
  HEq.rfl

private lemma snView_input_heq (x : ((snOmega p).reindex X).hcell Y i) :
    HEq (snView X Y i x) x :=
  differentialView_heq Y X DiffSpace.deRham (LogFam.spaces (snF p)) x

private lemma snView_cast (x : ((snOmega p).reindex X).hcell Y i) :
    cast (congrArg (fun F => (H X Y i (F L) : Type _)) (logSeries_eq p))
      (snView X Y i x) = trayView X Y i (snOmega p) x :=
  eq_of_heq ((cast_heq _ _).trans
    ((snView_input_heq X Y x).trans (trayView_input_heq X Y (snOmega p) x).symm))

lemma map_of_tray
    (x : ((snOmega p).reindex X).hcell Y i)
    (z : ((S p L).reindex X).hcell Y i)
    (h : ((snBasic p L).reindex X).hcell Y i z =
      (((snOmega p).toTrunc L).reindex X).hcell Y i x) :
    map X Y i (snBasicMap p L) (trayView X Y i (S p L) z) =
      map X Y i (logTruncate p L) (snView X Y i x) := by
  have := congrArg (trayView X Y i (snBrutal p L)) h
  rw [trayView_map, trayView_map] at this
  rw [logTruncate, pieceMap_cast X Y (logSeries_eq p) (snTruncate p)]
  rw [snView_cast]
  exact this

attribute [local irreducible] snView trayView

lemma map_of_matches {x z} (h : Matches (Y := Y) (i := i) (L := L) (permits_sn X) x z) :
    map X Y i (snBasicMap p L) (trayView X Y i (S p L) z) =
      map X Y i (logTruncate p L) (snView X Y i x) := by
  apply map_of_tray
  rw [snBasic_reindex, TrayCoeffs.reindex_toTrunc]
  exact h.symm

lemma ticket [PM.Primitive.{1,0}] (sound : Witness.Sound)
    {B : Type} [CommRing B] {M : J ⥤ LogSch}
    {c : LogSch.DChart (Prelog.units B).bundle M} {α : B →+* W p}
    {m : total (X ⋙ snF p) ⟶ M} {l : LogCenters (X ⋙ openF p ⋙ arith p) .small M}
    (h : Square m l) {hm : OverModel c α m}
    (hl : OverCenter (X := X ⋙ openF p) c α l)
    {x y} (r : hm.Agrees (permits_sn X) L x y) :
    Ticket Witness.comparison L hl (snClass X Y i x) y := by
  obtain ⟨a,s,e⟩ := h.reaches Y i hm hl y
  obtain ⟨t,ht⟩ := ((stamp_good p).func ..).exists a
  refine ⟨t, sound.trunc (witness_of_piece X Y (map_of_matches X Y r) s ht), fun n => ?_⟩
  have g := e n
  rw [ht n] at g
  exact (PM.hpre_period p (.fine L) n (baseO p) (X ⋙ openF p) Y t).symm.trans g

end Piece

class TateCalculation : Prop where
  witness {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (L : ℕ) :
    Witness p L _ _ (Gm.dlogD (Qpbar p)) (PP.pay L
      ((-PD.t L ⊤ (tateCycloAt p ι)) ⊗ₜ[ℤ_[p]] Gm.kummerZ ι p))

lemma correctWitness [EtFinite] [RightOK] [Tray.Poincare.{0}]
    [Geo.LogComparison] [TateCalculation] :
    Witness.Correct where
  finite p _ X i := X.finite_ET p i
  good := witness_good
  fil _ := witness_fil
  tate := TateCalculation.witness

lemma model [PM.Primitive.{1,0}] [PP.Strengthening] (h : Witness.Correct) :
    Witness.comparison.Model where
  toSpec := PP.Strengthening.spec _ h.weak
  sn sq _ hl _ _ _ r := ticket _ _ h.toSound sq hl r

end OAI.NumberTheory.Transcendence.Deep.Period

namespace OAI.NumberTheory.Transcendence.Deep

open Period

theorem AbsoluteComparison.assemblyStep
    [PM.Primitive.{1,0}]
    [EtFinite] [RightOK] [Tray.Poincare.{0}]
    [Geo.LogComparison] [TateCalculation] [PP.Strengthening] :
    AbsoluteComparison where
  sound := correctWitness.toSound
  toModel := by unfold comparisonPP; exact model correctWitness

end OAI.NumberTheory.Transcendence.Deep
