module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Relay
public import OAI.NumberTheory.Transcendence.Deep.Frob.Honest
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPProjective
public import OAI.NumberTheory.Transcendence.Deep.Integral.PrimitiveSpec

/-!
# Evaluating quotient U at valuation rings

We continue the relay to `PM`.

1. Valuation centers give a map of residues on the fixed site, through
   reduction mod `p^(n + 1)` (and even mod p for coarse PM).
2. The base ring chart of model evaluation, from a map to the unramified
   base, also factors through reduction mod `p^(n + 1)` (also as a coarse PD
   map in the coarse case).
3. We can thus evaluate fine and coarse U at PM. We show the evaluations
   of voucher classes are compatible in precision and length, governed in
   finite length by model evaluation on supplies, and in coarse case
   intertwine crystalline operations and period Frobenius.
4. Using primitive comparison we package these periods as integral
   étale tensors (coupons). Under the `PP.Model` hypothesis they redeem
   the de Rham classes, giving the asserted compatibility of PP with
   crystalline operations.

Note the harmless offset of one: PM with precision n, quotient model
with precision n+1.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Crys.Relay

open PM Period PLRingCoeffs Arith.Local

variable {p : ℕ} [Fact p.Prime] {J : Type} [SmallCategory J]
    {R : Type} [CommRing R] {D : J ⥤ SchFT R}

variable (X : J ⥤ SchFT (Qpbar p)) (s : PM.Cut) (n : ℕ)

abbrev G := X ⋙ arith p
abbrev target := vCoeffs p s n (G X)

lemma d_zero (j q x) : (((target X s n).obj j).stalk q).d x = 0 := rfl
lemma dlog_zero (j q x) : (((target X s n).obj j).stalk q).dlog x = 0 := rfl

attribute [local irreducible] PM.tray TraySh.U TraySh.U.map CxSh.sectionCx CxSh.god Cx.H

lemma target_src_log (j) : ((target X s n).src.obj j).log.IsLog :=
  ((target X s n).obj j).src_isLog

lemma target_res_log (j) : ((target X s n).res.obj j).log.IsLog :=
  ((target X s n).obj j).res_isLog

lemma target_src_kill : (target X s n).src.Kills (N p n) := fun j q => by
  rw [N, Nat.cast_pow, pow_succ]
  exact mul_eq_zero_of_left (fits_vCoeffs p s n (G := G X) j q).killed0 _

lemma target_res_kill : (target X s n).res.Kills (N p n) := fun j q => by
  let f := (((target X s n).red.app j).stalk q).ring
  rw [← map_natCast f, target_src_kill, map_zero]

lemma target_kills : (target X .coarse n).res.Kills p := fun j q =>
  coarse_char p ((input ((G X).obj j)).stalk q) n

lemma target_zero_kills : (target X .coarse n).res.Kills (N p 0) :=
  show PLRingCoeffs.Kills (p ^ 1) _ by rw [pow_one]; exact target_kills X n

lemma target_frob :
    (φMap p n (G X)).res = frob p (target_kills X n) := by
  refine Map.ext (funext fun j => ?_)
  rw [φMap_res_app]
  refine PLRingSh.Map.ext_stalk (fun q => ?_)
  change _ = PLRing.frob p (target_kills X n j q)
  exact PLRing.Hom.ext (RingHom.ext fun x => (PLRing.frob_ring ..).symm) rfl

/-! ## Chart -/

section

variable (α : R →+* W p)

abbrev eb : TrayCoeffs.Chart (PDBase.basic R).tray (target X s n) :=
  ((baseW p).reindex X).evalChart p s n α

def targetChart : Chart (Prelog.units (Stage p R n)).bundle (target X s n).src :=
  (eb X s n α).source.quotLiftN (mk_quot p R n) (target_src_log X s n) (target_src_kill X s n)

lemma targetChart_pre :
    (targetChart X s n α).pre (u (mk p R n)) = (eb X s n α).source :=
  Chart.quotLift_pre ..

lemma liftable :
    (targetChart X s n α).PDLiftable (PDBase.basic (Stage p R n)) :=
  fun j => ⟨fun _ => PDFil.trivial_map _ _, fun q _ => d_zero X s n j q _,
    fun q _ => dlog_zero X s n j q _⟩

lemma coarse_fil {T : Tray} (h : Fits p .coarse n T) (f : Stage p R n →+* T.deg0) :
    (pd p R n).fil.Map T.toPDFil f := by
  rw [PDBase.map_fil_iff, pd_π, map_natCast, pd_pd]
  exact ⟨fun i => h.coarse_le rfl i (h.coarse_mem rfl), fun i =>
    (h.coarse_zp rfl (f.comp (PadicInt.recNil (ModPower.isNilpotent p R (n + 1)))) i).symm⟩

lemma liftable_coarse : (targetChart X .coarse n α).PDLiftable (pd p R n) :=
  fun j => ⟨fun q => coarse_fil n (fits_vCoeffs p .coarse n (G := G X) j q) _,
    (liftable X .coarse n α j).hd, (liftable X .coarse n α j).hl⟩

abbrev fb := (targetChart X s n α).pdLift _ (liftable X s n α)
abbrev cb := (targetChart X .coarse n α).pdLift _ (liftable_coarse X n α)

variable {s n} {t : PM.Cut} {m : ℕ}

lemma eb_lower (le : t ≤ s) (h : m ≤ n) :
    (eb X s n α).post (lowerMap p (G X) le h) = eb X t m α := by
  rw [eb, ValBase.evalChart, ← TrayCoeffs.Chart.post_pre, lower_strictChart]

lemma targetChart_lower (le : t ≤ s) (h : m ≤ n) :
    (targetChart X s n α).post (lowerMap p (G X) le h).src =
      (targetChart X t m α).pre (u (down p R h)) := by
  apply Chart.quotExt (mk_quot p R n) (target_src_log X t m)
  rw [Chart.post_pre, targetChart_pre, ← TrayCoeffs.Chart.post_source, eb_lower,
    Chart.pre_pre, down_mk, targetChart_pre]

variable (n) (r : Power p R) (w : Power p (W p)) (h : α.comp r.φ = w.φ.comp α)
include h

lemma eb_phi :
    (eb X .coarse n α).post (φMap p n (G X)) =
      (eb X .coarse n α).pre (Tray.basicMap r.φ) := by
  rw [eb, ValBase.evalChart, ← TrayCoeffs.Chart.post_pre, φ_strictChart _ _ _ w.φ
    (fun x => dvd_sub_comm.mpr (w.modp x)), TrayCoeffs.Chart.pre_pre,
    TrayCoeffs.Chart.pre_pre]
  exact congrArg _ (congrArg Tray.basicMap h.symm)

lemma targetChart_phi :
    (targetChart X .coarse n α).post (φMap p n (G X)).src =
      (targetChart X .coarse n α).pre (u (psi r n)) := by
  have eqn : (u (psi r n)).comp (u (mk p R n)) = (u (mk p R n)).comp (u r.φ) := rfl
  apply Chart.quotExt (mk_quot p R n) (target_src_log X .coarse n)
  rw [Chart.post_pre, targetChart_pre, ← TrayCoeffs.Chart.post_source, eb_phi X n α r w h,
    Chart.pre_pre, eqn, ← Chart.pre_pre, targetChart_pre]
  rfl

end

/-! ## Residues -/

variable {X}
variable (l : LogCenters (G X) .small (total (Fam D)))

abbrev er : Map l.sitesMap (P D) (target X s n).res :=
  l.pl.post (anchorMap p s n (G X))

abbrev resMap (k) (h : (target X s n).res.Kills (N p k)) :
    Map l.sitesMap (Q p D k) (target X s n).res :=
  ((P D).isModN (N p k)).lift (target_res_log X s n) (er s n l)
    (fun j q => (PLRing.Hom.span_nat_le_ker (((er s n l).app j).stalk q) _).mpr (h j q))

lemma resMap_mk (k h) :
    (resMap s n l k h).arrow.comp ((P D).mkModN _).arrow = (er s n l).arrow :=
  by rw [resMap, Map.IsQuot.lift_comp]

abbrev fr := resMap s n l n (target_res_kill X s n)
abbrev cr := resMap .coarse n l 0 (target_zero_kills X n)

lemma fr_mk :
    (fr s n l).arrow.comp ((P D).mkModN _).arrow = (er s n l).arrow := resMap_mk ..

lemma cr_compat :
    (cr n l).arrow.comp (lower p D (Nat.zero_le n)).arrow = (fr .coarse n l).arrow := by
  apply ((P D).isModN _).ext_arrow (target_res_log X .coarse n)
  rw [Arrow.comp_assoc, lower, lowerN_mk, fr_mk]
  exact resMap_mk ..

variable {s n} {t : PM.Cut} {m : ℕ}

lemma fr_lower (le : t ≤ s) (h : m ≤ n) :
    (lowerMap p (G X) le h).res.arrow.comp (fr s n l).arrow =
      (fr t m l).arrow.comp (lower p D h).arrow := by
  apply ((P D).isModN _).ext_arrow (target_res_log X t m)
  rw [Arrow.comp_assoc, Arrow.comp_assoc, fr_mk, lower, lowerN_mk, fr_mk,
    er, er, Map.post_arrow, ← Arrow.comp_assoc, ← Map.pre_arrow, lowerMap_anchor, Map.post_arrow]

/-! ## Evaluation -/

variable (s n) {l} {α : R →+* W p} (hl : OverCenter (X := X) (chart D) α l)

section
include hl

lemma er_chart :
    (chart D).post (er s n l) = (eb X s n α).source.post (target X s n).red :=
  ValBase.evalChart_square p s n ((baseW p).reindex X) (chart D) l.pl α hl.pl

lemma fr_chart :
    (quotientChart p D n).post (fr s n l) =
      (targetChart X s n α).post (target X s n).red := by
  apply Chart.quotExt (mk_quot p R n) (target_res_log X s n)
  rw [Chart.post_pre, Chart.post_pre, quotient_pre, Chart.post_post, targetChart_pre,
    ← er_chart s n hl]
  exact Chart.post_congr _ (fr_mk s n l)

lemma cr_chart :
    (coarseChart p D n).post (cr n l) =
      (targetChart X .coarse n α).post (target X .coarse n).red := by
  rw [← fr_chart .coarse n hl, coarseChart, ← lower_chart, Chart.post_post]
  exact Chart.post_congr _ (cr_compat n l)

end

abbrev fineEval : TrayCoeffs.Map l.sitesMap (fine p D n s.len) (vPlus p s n (G X)) :=
  (quotientChart p D n).valid_basic.eval _ (fb X s n α) (fr s n l) (fr_chart s n hl)

abbrev coarseEval : TrayCoeffs.Map l.sitesMap (coarse p D n) (vPlus p .coarse n (G X)) :=
  (valid p D n).eval ⊤ (cb X n α) (cr n l) (cr_chart n hl)

lemma fineEval_mk :
    (fineEval s n hl).arrow.comp (fineMK p D n s.len).arrow = (hl.eval s n).arrow := by
  symm
  rw [← TrayCoeffs.Arrow.id_comp (hl.eval s n).arrow, ← TrayCoeffs.Map.id_arrow,
    ← TrayCoeffs.Map.plus_id (target X s n) s.len]
  rw [fineMK, Chart.UBmap]
  apply Chart.Valid.eval_naturality
  · rw [TrayCoeffs.Chart.post_id]
    apply TrayCoeffs.Chart.source_ext
    rw [TrayCoeffs.Chart.pre_source (fb X s n α)]
    exact (targetChart_pre X s n α).symm
  · rw [TrayCoeffs.Map.id_res, Map.id_arrow, Arrow.id_comp, fr_mk]

lemma coarseEval_compat :
    (coarseEval n hl).arrow.comp (coarsen p D n).arrow = (fineEval .coarse n hl).arrow := by
  symm
  rw [← TrayCoeffs.Arrow.id_comp (fineEval .coarse n hl).arrow, ← TrayCoeffs.Map.id_arrow,
    ← TrayCoeffs.Map.plus_id (target X .coarse n) Cut.coarse.len]
  apply Chart.Valid.eval_naturality
  · rw [TrayCoeffs.Chart.post_id]
    apply TrayCoeffs.Chart.source_ext
    rw [TrayCoeffs.Chart.pre_source, Chart.pre_id]
    rfl
  · rw [TrayCoeffs.Map.id_res, Map.id_arrow, Arrow.id_comp, cr_compat]

lemma coarseEval_phi (r : Power p R) (w : Power p (W p)) (h : α.comp r.φ = w.φ.comp α) :
    (φPlus p n (G X)).arrow.comp (coarseEval n hl).arrow =
      (coarseEval n hl).arrow.comp (phi D r n).arrow := by
  apply Chart.Valid.eval_naturality
  · apply TrayCoeffs.Chart.source_ext
    rw [TrayCoeffs.Chart.post_source, TrayCoeffs.Chart.pre_source]
    exact targetChart_phi X n α r w h
  · rw [target_frob, frob_nat_arrow p (kills p D)]

variable {s n}

lemma fineEval_lower (le : t ≤ s) (h : m ≤ n) :
    (lowerPlus p (G X) le h).arrow.comp (fineEval s n hl).arrow =
      (fineEval t m hl).arrow.comp (fineLower p D (Cut.len_mono le) h).arrow := by
  rw [fineLower, Chart.UBmap]
  apply Chart.Valid.eval_naturality
  · apply TrayCoeffs.Chart.source_ext
    rw [TrayCoeffs.Chart.post_source, TrayCoeffs.Chart.pre_source]
    exact targetChart_lower X α le h
  · exact fr_lower l le h

variable [Tray.Poincare.{0}] (d : Tower p D) (hc : HasCoord (Fam D))
    {A : Cell J} {i : ℤ}

def record (x : H D A i) (s : Cut) (n : ℕ) : (vPlus p s n (G X)).hcell A i :=
  (fineEval s n hl).hcell A i (voucher d hc x n s.len)

lemma Supplies.record {x : H D A i} {a : (source D s.len).hcell A i} (ha : Supplies x a) (n : ℕ) :
    (hl.eval s n).hcell A i a = record hl d hc x s n := by
  rw [Relay.record, ← ha.voucher d hc, TrayCoeffs.Map.triangle (fineEval_mk s n hl)]

lemma record_lower (x : H D A i) (le : t ≤ s) (h : m ≤ n) :
    (lowerPlus p (G X) le h).hcell A i (record hl d hc x s n) = record hl d hc x t m := by
  rw [record, record, TrayCoeffs.Map.square (fineEval_lower hl le h), voucher_lower]

lemma record_coarse (x : H D A i) (n : ℕ) :
    record hl d hc x .coarse n = (coarseEval n hl).hcell A i (coarseVoucher d hc x n) :=
  (TrayCoeffs.Map.triangle (coarseEval_compat n hl) _).symm

lemma record_phi (r : Power p R) (w : Power p (W p)) (h : α.comp r.φ = w.φ.comp α)
    (g : AbsPhi comparisonOp r D A i) (x : H D A i) (n : ℕ) :
    (φPlus p n (G X)).hcell A i (record hl d hc x .coarse n) =
      record hl d hc (g.φ x) .coarse n := by
  rw [record_coarse, record_coarse, TrayCoeffs.Map.square (coarseEval_phi n hl r w h),
    phi_coarseVoucher d r hc g]

end OAI.NumberTheory.Transcendence.Deep.Crys.Relay

/-! ## Integral receipts -/

namespace OAI.NumberTheory.Transcendence.Deep.Crys.Relay

open PM Period Arith.Local PP
open scoped TensorProduct

attribute [local irreducible] PM.tray TraySh.U TraySh.U.map CxSh.sectionCx CxSh.god Cx.H
  CxSh.Arrow.rg

variable {p : ℕ} [Fact p.Prime] {J : Type} [SmallCategory J]
    {R : Type} [CommRing R] {D : J ⥤ SchFT R}
    (X : J ⥤ SchFT (Qpbar p)) (A : Cell J) (i : ℤ)

abbrev coeffBase := (baseO p).reindex X

lemma pmGood : PM.Good (coeffBase X) A :=
  fun j => ⟨arSpace.toBase (incl p) (X.obj (A.X j)),
    inferInstanceAs (IsSFT (X.obj (A.X j)).π),
    inferInstanceAs (IsProper (𝟙 (Sp (O p)))), rfl⟩

lemma pmCorrect [Primitive.{0, 0}] (s) :
    Correct p s (coeffBase X) A i :=
  Primitive.correct p s (pmGood X A) i

abbrev Receipt (L : ℕ∞) := PC p L ⊗[ℤ_[p]] (A.map X).ETZ p i

lemma toPiece_bijective (L : ℕ∞) : Function.Bijective (toPiece A i X L) :=
  ((A.mapETZX X (SFT.forget _) p i).baseChange _ (PC p L) _ _).bijective

variable {X A i} [Tray.Poincare.{0}] {α : R →+* W p}
    {l : LogCenters (G X) .small (total (Fam D))}
    (hl : OverCenter (X := X) (chart D) α l)
    (d : Tower p D) (hc : HasCoord (Fam D))

def Represents (x : H D A i) (s : Cut) (b : Receipt X A i s.len) : Prop :=
  ∀ n, period p s n (coeffBase X) A i (toPiece A i X s.len b) = record hl d hc x s n

lemma exists_receipt [Primitive.{0, 0}] (x : H D A i) (s : Cut) :
    ∃! b, Represents hl d hc x s b := by
  obtain ⟨y, hy⟩ := (pmCorrect X A i s).realize (record hl d hc x s)
    (fun h => record_lower hl d hc x le_rfl h)
  obtain ⟨b, rfl⟩ := (toPiece_bijective X A i s.len).surjective y
  exact ⟨b, hy, fun b' hb' => (toPiece_bijective X A i s.len).injective
    ((pmCorrect X A i s).unique (fun n => (hb' n).trans (hy n).symm))⟩

variable {hl d hc} {x : H D A i} {s t : Cut}

lemma Represents.lower {b} (h : Represents hl d hc x s b) (le : t ≤ s) :
    Represents hl d hc x t (tensorCoeff (PD.lowerAlg (Cut.len_mono le) le_rfl) b) := by
  intro n
  rw [← record_lower hl d hc x le (le_refl n), ← h]
  erw [PM.lower_period p (coeffBase X) le (le_refl n) (toPiece A i X s.len b),
    toPiece, ← tensorCoeff_baseChange]
  rfl

lemma Represents.coarsen {b} (h : Represents hl d hc x (.fine ⊤) b) :
    Represents hl d hc x .coarse b := by
  have e : PD.lowerAlg (Cut.len_mono Cut.coarsen) (le_refl ⊤) =
      AlgHom.id ℤ_[p] (PC p ⊤) := AlgHom.ext (fun a => PD.lower_self a)
  simpa only [e, tensorCoeff_id] using h.lower Cut.coarsen

lemma Represents.phi {b} (hb : Represents hl d hc x .coarse b)
    (r : Power p R) (w : Power p (W p)) (h : α.comp r.φ = w.φ.comp α)
    (g : AbsPhi comparisonOp r D A i) :
    Represents hl d hc (g.φ x) .coarse (tensorCoeff (PD.φAlg p (O p) ⊤) b) := by
  intro n
  rw [← record_phi hl d hc r w h g, ← hb]
  erw [PM.φ_period p n (coeffBase X) (toPiece A i X Cut.coarse.len b),
    toPiece, ← tensorCoeff_baseChange]
  rfl

lemma Supplies.represents {pp : PP} {x' : (A.map X).HD i} {L : ℕ} {a}
    (ha : Supplies x a) (ht : Ticket pp L hl x' a) (d : Tower p D) (hc : HasCoord (Fam D)) :
    ∃ b, Represents hl d hc x (.fine L) b ∧ pp.trunc L x' = pay L b := by
  obtain ⟨b, h, k⟩ := ht
  exact ⟨b, fun n => (k n).trans (ha.record (s := .fine L) hl d hc n), h⟩

lemma Represents.redeems [Primitive.{0, 0}] {b} (hb : Represents hl d hc x .coarse b)
    {pp : PP} {x' : (A.map X).HD i}
    (ht : ∀ L : ℕ, ∃ a, Supplies x a ∧ Ticket pp L hl x' a) :
    pp.Redeems b x' := by
  obtain ⟨b', hb'⟩ := (exists_receipt hl d hc x (.fine ⊤)).exists
  obtain rfl := (exists_receipt hl d hc x .coarse).unique hb hb'.coarsen
  refine redeems_iff.mpr (fun L => ?_)
  obtain ⟨a, ha, k⟩ := ht L
  obtain ⟨c, h, e⟩ := ha.represents k d hc
  rw [(exists_receipt hl d hc x (.fine L)).unique h (hb'.lower (Cut.fine_mono le_top))] at e
  exact e.symm

end OAI.NumberTheory.Transcendence.Deep.Crys.Relay

/-! ## Compatibility on good models -/

namespace OAI.NumberTheory.Transcendence.Deep.Crys.Relay

open Arith.Local Period PP

attribute [local irreducible] PM.tray TraySh.U TraySh.U.map CxSh.sectionCx CxSh.god Cx.H
  CxSh.Arrow.rg

variable {p : ℕ} [Fact p.Prime] {J : Type} [SmallCategory J]
    {R : Type} [CommRing R] {D : J ⥤ SchFT R}
    {X : J ⥤ SchFT (Qpbar p)} {A : Cell J} {i : ℤ}
    (hd : Good D) (α : R →+* W p)
    (c : SFT.CartNat (Sp.map (generify α)) X D)

set_option maxHeartbeats 450000 in
lemma fromN_eq_open (x : (A.map X).HN i) :
    (A.map X).fromN i x = openClass X A i (A.mapN X i x) := by
  have h : openView X A i (A.mapN X i x) = Piece.pin X A i (Geo.N (Qpbar p)) x :=
    Piece.view_hpre X A i (LogFam.coeffs (LogFam.ofSFT (Sp (Qpbar p)))) x
  exact ((openClass_apply X A i (A.mapN X i x)).trans
    (congrArg ((A.map X).fromN i) ((congrArg (Piece.pin X A i (Geo.N (Qpbar p))).symm h).trans
      ((Piece.pin X A i (Geo.N (Qpbar p))).symm_apply_apply x)))).symm

lemma overModel : OverModel (F := openUnits X) (chart D) α c.units.total := by
  intro j
  erw [chart_geom (Fam D)]
  exact congrArg LogSch.Hom.hom (c.units.app j).w

include hd in
lemma proper (j : J) : IsProper ((chart D).app j).geom := by
  erw [chart_geom (Fam D)]
  have := hd.projective j
  exact IsProjective.isProper (D.obj j).π

abbrev centers := (overModel α c).centers (proper hd)

lemma inc : OverCenter (X := X) (chart D) α (centers hd α c) :=
  overModel α c

lemma Supplies.agrees {L : ℕ∞} {x : H D A i} {a : (source D L).hcell A i} (ha : Supplies x a) :
    (overModel α c).Agrees (permits_units X) L (pullH c A i x) a :=
  (ha.map le_rfl c.units).symm

variable (pp : PP) [pp.Model]

set_option maxHeartbeats 1200000 in
lemma Supplies.ticket {L : ℕ} {x : (A.map D).HN i} {a : (source D L).hcell A i}
    (ha : Supplies (A.mapN D i x) a) :
    Ticket pp L (inc hd α c) ((A.map X).fromN i ((A.cartAlong c).pullN i x)) a := by
  rw [fromN_eq_open, mapN_pull]
  exact pp.ticket (hd.bc c).smooth (hd.bc c).projective (fun _ => rfl)
    (inc hd α c) (ha.agrees α c)

variable [Tray.Poincare.{0}] [PM.Primitive.{0, 0}]

lemma redeem_cart (d : Tower p D) {x : (A.map D).HN i} {b}
    (h : Represents (inc hd α c) d hd.coord (A.mapN D i x) .coarse b) :
    pp.Redeems b ((A.map X).fromN i ((A.cartAlong c).pullN i x)) := by
  apply h.redeems
  intro L
  obtain ⟨a, ha⟩ := exists_supplies hd.coord (A.mapN D i x) L
  exact ⟨a, ha, ha.ticket hd α c pp⟩

include hd in
lemma redeemed_cart (x : (A.map D).HN i) :
    pp.Redeemed ((A.map X).fromN i ((A.cartAlong c).pullN i x)) := by
  obtain ⟨b, h⟩ := (exists_receipt (inc hd α c) default hd.coord (A.mapN D i x) .coarse).exists
  exact ⟨b, redeem_cart hd α c pp default h⟩

include hd in
lemma match_cart (r : Power p R) (w : Power p (W p)) (h : α.comp r.φ = w.φ.comp α)
    (g : AbsPhi comparisonOp r D A i) (x : (A.map D).HN i) :
    pp.Match ((A.map X).fromN i ((A.cartAlong c).pullN i x))
      ((A.map X).fromN i ((A.cartAlong c).pullN i (g.φN x))) := by
  obtain ⟨b, hb⟩ := (exists_receipt (inc hd α c) default hd.coord (A.mapN D i x) .coarse).exists
  refine Redeems.match_phi (PD.φAlg p (O p) ⊤) (fun _ => rfl) (redeem_cart hd α c pp default hb)
    (redeem_cart hd α c pp default ?_)
  rw [g.mapN_φN]
  exact hb.phi r w h g

lemma honest : pp.Honest := by
  intro p hp R _ σ α e J _ D hd A i X f x
  subst σ
  exact redeemed_of_cart (SFT.cartNat ..) (redeemed_cart hd α _ pp x) f

lemma integral : pp.Integral comparisonOp := by
  intro p hp R _ r σ hs J _ D hd A i g X f x
  obtain ⟨α, w, rfl, h⟩ := hs
  exact match_of_cart pp (SFT.cartNat ..) (match_cart hd α _ pp r w h g x) f

end OAI.NumberTheory.Transcendence.Deep.Crys.Relay
