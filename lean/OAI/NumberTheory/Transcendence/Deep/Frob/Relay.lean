module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Evaluation
public import OAI.NumberTheory.Transcendence.Deep.Tray.ModNCoeffs
import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic

/-!
# Relay through reduction on the fixed site

To compare model and valuation periods in p-primary thickness we
will need to use U on the reduction of the model, but on the site of
the *original* model. Indeed the original model (not its reduction)
is the target of the valuation centers.

For a diagram D over R and a tower of reductions D_n modulo
`p^(n+1)`, form U of the structure sheaf of D modulo this power
(`fine`). At length `⊤` we specialize it to U on D_n and evaluate
to de Rham on D_n. Under tray Poincaré and the coordinate
condition these specialize/evaluate maps are isomorphisms on
cohomology, letting us pass de Rham classes of D to U-classes.
The same in the coarse case, where we take the structure sheaf
modulo p but use as base R_n with PD on (p).
In the coarse case we see a Frobenius action on U and we then
transport `AbsPhi` to U-classes.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg Cx.H
    TraySh.U TraySh.U.map

lemma Tray.acyclic_of_res (T : Tray) {R : Type*} [CommRing R] [Subsingleton R]
    (f : R →+* T.res.A) : T.cx.Acyclic := by
  have h : IsUnit (0 : T.deg0) := T.red_ring_isUnit 0 (by
    rw [map_zero, ← map_zero f]
    exact (isUnit_of_subsingleton _).map f)
  have : Subsingleton T := by
    by_contra! ht
    exact (h.map (algebraMap T.deg0 T)).ne_zero rfl
  intro i
  have : Subsingleton (T.cx.E i) := ⟨fun _ _ => GA.Piece.ext (this.elim _ _)⟩
  infer_instance

namespace PLRingSh.Chart.IsReduction

variable {S T : LogSch} {A : PLRing.{0, 0}} {c : LogSch.Chart A S}
    {i : T ⟶ S} {N : ℕ} (h : c.IsReduction (powerIdeal N _) i)
include h

lemma isModN (y) : (i.stalkMap y).IsModN N where
  surj := h.stalk_surjective y
  strict := h.strict y
  isLog := T.isLog y
  ker := (h.ker_stalk y).trans ((Ideal.map_span _ _).trans (by rw [Set.image_singleton, map_natCast]; rfl))

lemma top {x} (hx : x ∉ Set.range i.hom) : powerIdeal N (S.X.Os x) = ⊤ := by
  have := h.closed
  rw [← i.hom.isClosedEmbedding.isClosed_range.closure_eq,
    ← i.hom.support_ker, h.ker] at hx
  have hs : x ∉ (c.ideal (powerIdeal N _)).support := hx
  rw [Scheme.IdealSheafData.mem_support_iff_stalk_ne_top, stalk_ideal,
    powerIdeal, Ideal.map_span, Set.image_singleton, map_natCast, not_ne_iff] at hs
  exact hs

end PLRingSh.Chart.IsReduction

lemma PLRing.Hom.IsQuot.subsingleton {P Q : PLRing} {f : P.Hom Q} {I : Ideal P.A}
    (h : f.IsQuot I) (e : I = ⊤) : Subsingleton Q.A :=
  subsingleton_of_zero_eq_one (by rw [← map_one f.ring]; exact
    ((h.eq_zero _).mpr (e.symm ▸ Submodule.mem_top)).symm)

namespace TrayCoeffs.Map

variable {J : Type*} [Category* J] {W : Cell J} {i : ℤ}
variable {X Y Z T : Sites J}
variable {M : TrayCoeffs X} {N : TrayCoeffs Y} {P : TrayCoeffs Z} {Q : TrayCoeffs T}
variable {f : Y.Map X} {g : Z.Map Y} {p : T.Map X} {q : Z.Map T} {k : Z.Map X}
variable {u : Map f M N} {v : Map g N P} {s : Map p M Q} {t : Map q Q P} {r : Map k M P}

lemma square (h : v.arrow.comp u.arrow = t.arrow.comp s.arrow) (x) :
    v.hcell W i (u.hcell W i x) = t.hcell W i (s.hcell W i x) :=
  Arrow.hcell_square h x

lemma triangle (h : v.arrow.comp u.arrow = r.arrow) (x) :
    v.hcell W i (u.hcell W i x) = r.hcell W i x := by
  rw [← arrow_hcell, ← arrow_hcell, ← Arrow.hcell_comp_apply, h]
  rfl

end TrayCoeffs.Map

namespace Deep.Crys.Relay

open PLRingCoeffs LogFam

variable (p : ℕ) {R S : Type} [CommRing R] [CommRing S]
variable {J : Type} [SmallCategory J] (D : J ⥤ SchFT R)
variable {A : Cell J} {i : ℤ}

abbrev u (f : R →+* S) := (Prelog.unitsMap f).bundle
abbrev P := pls (Fam D)
abbrev chart := (LogSch.unitsChart R).fam (Fam D)

lemma chart_nat {E : J ⥤ SchFT S} {σ : R →+* S}
    (η : DMap (Fam E) (Fam D) (LogSch.unitsMap (Sp.map σ))) :
    (chart D).post η.plsMap = (chart E).pre (u σ) :=
  PLRingSh.Chart.fam_nat (LogSch.Hom.pull_unitsChart σ) η

abbrev Stage (R : Type) [CommRing R] (n : ℕ) := ModPower p R (n + 1)
abbrev N (n : ℕ) := p ^ (n + 1)
abbrev Q (n : ℕ) := (P D).modN (N p n)
abbrev mk (R : Type) [CommRing R] (n : ℕ) : R →+* Stage p R n := ModPower.mk p (n + 1)

lemma mk_quot (R : Type) [CommRing R] (n : ℕ) : (u (mk p R n)).IsModN (N p n) where
  surj := ModPower.mk_surjective p _
  strict := Prelog.unitsMap_strict _
  isLog := Prelog.units_isLog _
  ker := Ideal.mk_ker.trans ((Ideal.span_singleton_pow ..).trans (by rw [N, Nat.cast_pow]))

def quotientChart (n) : Chart (Prelog.units (Stage p R n)).bundle (Q p D n) :=
  ((chart D).post ((P D).mkModN _)).quotLiftN (mk_quot p R n)
    ((P D).modN_isLog _) ((P D).modN_kill _)

lemma quotient_pre (n) :
    (quotientChart p D n).pre (u (mk p R n)) =
      (chart D).post ((P D).mkModN (N p n)) :=
  Chart.quotLift_pre ..

abbrev down (R : Type) [CommRing R] {m n : ℕ} (h : m ≤ n) :
    Stage p R n →+* Stage p R m :=
  ModPower.down p (Nat.succ_le_succ h)

abbrev lower {m n} (h : m ≤ n) : (Q p D n).Hom (Q p D m) :=
  (P D).lowerN (pow_dvd_pow _ (Nat.succ_le_succ h))

lemma down_mk {m n} (h : m ≤ n) :
    (u (down p R h)).comp (u (mk p R n)) = u (mk p R m) := rfl

lemma lower_chart {m n} (h : m ≤ n) :
    (quotientChart p D n).post (lower p D h) = (quotientChart p D m).pre (u (down p R h)) := by
  apply Chart.quotExt (mk_quot p R n) ((P D).modN_isLog _)
  rw [Chart.post_pre, quotient_pre, Chart.pre_pre, down_mk, quotient_pre, Chart.post_post]
  exact Chart.post_congr _ ((P D).lowerN_mk _)

variable {p D} (d : Tower p D)

lemma reduction (n j) :
    ((LogSch.unitsChart R).pull ((Fam D).obj j).π).IsReduction (powerIdeal (N p n) R)
      ((d.map n).app j).hom :=
  (PLRingSh.Chart.IsReduction.of_affine (LogSch.unitsChart_isAffine R)
    (LogSch.unitsChart_isAffine _) (mk_quot p R n).surj (mk_quot p R n).ker
    (mk_quot p R n).strict (LogSch.Hom.pull_unitsChart (mk p R n))).baseChange
    ((d.bc n).app j).strict ((d.bc n).app j).sq

lemma P_log (D : J ⥤ SchFT R) (j) : ((P D).obj j).log.IsLog :=
  ((Fam D).obj j).total.isLog

/-- Map from the quotient to the actual reduction. -/
def spec (n) : Map (d.map n).sitesMap (Q p D n) (P (d.diag n)) :=
  ((P D).isModN (N p n)).lift (P_log _) (d.map n).plsMap
    (fun j y => ((reduction d n j).isModN y).ker.ge)

lemma spec_mk (n) :
    (spec d n).arrow.comp ((P D).mkModN _).arrow = (d.map n).plsMap.arrow :=
  Map.IsQuot.lift_comp ..

lemma spec_iso (n) : (spec d n).IsIso := fun j y =>
  ((P D).isModN (N p n) j _).iso_of_comp (by
    have e : (spec d n).pre ((P D).mkModN _) = (d.map n).plsMap :=
      Map.arrow_injective (by rw [Map.pre_arrow, spec_mk])
    change ((((spec d n).pre ((P D).mkModN _)).app j).stalk y).IsModN (N p n)
    rw [e]
    exact (reduction d n j).isModN y)

lemma spec_chart (n) :
    (quotientChart p D n).post (spec d n) = chart (d.diag n) := by
  apply Chart.quotExt (mk_quot p R n) (P_log _)
  rw [Chart.post_pre, quotient_pre, Chart.post_post, ← chart_nat D (d.map n)]
  exact Chart.post_congr _ (spec_mk d n)

lemma spec_down {m n} (h : m ≤ n) :
    (spec d m).arrow.comp (lower p D h).arrow =
      (d.down h).plsMap.arrow.comp (spec d n).arrow := by
  apply ((P D).isModN _).ext_arrow (P_log _)
  rw [Arrow.comp_assoc, Arrow.comp_assoc, spec_mk, lower, lowerN_mk, spec_mk, ← DMap.plsMap_comp]
  exact congrArg (fun η => (LogSch.plsMap η).arrow) (show
    (d.map m).total = ((d.map n).comp (d.down h)).total from
      NatTrans.ext (funext fun j => (d.down_hom h j).symm))

/-- Specialization to the actual reduction is bijective on cohomology. -/
lemma spec_bijective {n} {B : PLRing.{0, 0}} {e : PDBase B}
    {c : Chart B (Q p D n)} {c' : Chart B (P (d.diag n))}
    (v : c.Valid e) (v' : c'.Valid e) (w : c.post (spec d n) = c') (L) (A : Cell J) (i : ℤ) :
    Function.Bijective ((v.map v' (le_refl L) e.map_id (spec d n) w).hcell A i) := by
  apply TrayCoeffs.Map.bijective_hcell_of_rg
  intro j
  have := (reduction d n j).closed
  refine ((v.map_iso v' L (spec_iso d n) w).fq j).qiso_rg_of_closed
    (((d.map n).app j).hom.hom.isClosedEmbedding) ?_
  intro x hx
  have : Subsingleton (((Q p D n).obj j).stalk x).A :=
    ((P D).isModN (N p n) j x).subsingleton ((reduction d n j).top hx)
  exact Tray.acyclic_of_res (((v.univ L).obj j).stalk x) (R := (((Q p D n).obj j).stalk x).A)
    ((((v.residue L).app j).stalk x).ring)

section

variable {L L' : ℕ∞}

lemma allows (D : J ⥤ SchFT R) : (diffs (Fam D)).AllowsBase (chart D) :=
  (LogSch.unitsChart R).fam_allows (Fam D) (fun _ => LogSch.units_isCancel _)

abbrev source (D : J ⥤ SchFT R) := (chart D).UB

/-- The U-class evaluates to the given de Rham class. -/
def Supplies (x : H D A i) (a : (source D L).hcell A i) : Prop :=
  ((allows D).basic L).hcell A i a =
    ((allows D).baseTray.toTrunc L).hcell A i x

variable {x : H D A i} {a : (source D L).hcell A i}
    {E : J ⥤ SchFT S} {σ : R →+* S}
    (le : L' ≤ L) (f : DMap (Fam E) (Fam D) (LogSch.unitsMap (Sp.map σ)))

abbrev sourceMap := (chart D).UBmap _ le _ _ (chart_nat D f)

lemma Supplies.map (h : Supplies x a) :
    Supplies (f.hcell A i x) ((sourceMap le f).hcell A i a) := by
  unfold Supplies sourceMap
  rw [TrayCoeffs.Map.hcell_pre_post
    ((allows D).basic_nat (allows E) le σ f.allows (chart_nat D f)).symm, h]
  exact (TrayCoeffs.Map.hcell_pre_post (TrayCoeffs.Map.truncMap_pre _ _).symm _).symm

abbrev sourceEval (D : J ⥤ SchFT R) :=
  (allows D).basicFull (allows D).baseTray.at_top

lemma Supplies.eval {a : (source D ⊤).hcell A i} (h : Supplies x a) :
    (sourceEval D).hcell A i a = x := by
  apply (((allows D).baseTray.toTrunc_isIso (allows D).baseTray.at_top).fq.bijective_hcell A i).injective
  rw [← TrayCoeffs.Map.hcell_post, sourceEval, DiffCoeffs.AllowsBase.basicFull_trunc]
  exact h

lemma basic_bijective [Tray.Poincare.{0}]
    (h : HasCoord (Fam D)) (s : (PDBase.basic R).tray.Safe L) (A : Cell J) (i : ℤ) :
    Function.Bijective (((allows D).basic L).hcell A i) :=
  ((allows D).basic_fq (LogSch.unitsChart_fam_good h) s).bijective_hcell A i

lemma exists_supplies [Tray.Poincare.{0}] (h : HasCoord (Fam D)) (x : H D A i) (l : ℕ) :
    ∃ a : (source D l).hcell A i, Supplies x a :=
  (basic_bijective h ((PDBase.basic R).tray_safe.mpr fun he =>
    (ENat.natCast_ne_top l he).elim) A i).surjective _

end

section Fine

variable {m n : ℕ} {L L' : ℕ∞}
variable (p D)

/-- U with fine base `Stage`, on the fixed site. -/
abbrev fine (n) := (quotientChart p D n).UB

abbrev fineLower (le : L' ≤ L) (h : m ≤ n) : (fine p D n L).Hom (fine p D m L') :=
  (quotientChart p D _).UBmap _ le _ _ (lower_chart p D h)

abbrev fineMK (n L) : (source D L).Hom (fine p D n L) :=
  (chart D).UBmap _ le_rfl _ _ (quotient_pre p D n).symm

variable {p D}

lemma spec_chart_id (n) :
    (quotientChart p D n).post (spec d n) =
      (chart (d.diag n)).pre (Prelog.unitsMap (RingHom.id (Stage p R n))).bundle :=
  (spec_chart d n).trans (Chart.pre_id _).symm

abbrev fineSpec (n L) : TrayCoeffs.Map (d.map n).sitesMap (fine p D n L) (source (d.diag n) L) :=
  (quotientChart p D n).UBmap _ le_rfl (.id _) _ (spec_chart_id d n)

set_option maxHeartbeats 600000 in
lemma fineSpec_bijective (n L) (A : Cell J) (i : ℤ) :
    Function.Bijective ((fineSpec d n L).hcell A i) :=
  spec_bijective d _ _ (spec_chart d n) L A i

lemma fineSpec_lower (le : L' ≤ L) (h : m ≤ n) (a : (fine p D n L).hcell A i) :
    (fineSpec d m L').hcell A i ((fineLower p D le h).hcell A i a) =
      (sourceMap le (d.down h)).hcell A i ((fineSpec d n L).hcell A i a) := by
  apply TrayCoeffs.Map.square
  rw [← TrayCoeffs.Map.comp_arrow, ← TrayCoeffs.Map.comp_arrow]
  erw [fineSpec, fineLower, sourceMap, fineSpec,
    Chart.comp_UBmap _ _ _ le_rfl (spec_chart_id d m) le (lower_chart p D h),
    Chart.comp_UBmap _ _ _ le (chart_nat (d.diag n) (d.down h)) le_rfl (spec_chart_id d n)]
  apply Chart.UBmap_arrow_congr
  · rw [RingHom.id_comp, RingHom.comp_id]
  · rw [Map.comp_arrow, Map.comp_arrow]
    exact spec_down d h

lemma fineSpec_mk (n) (a : (source D L).hcell A i) :
    (fineSpec d n L).hcell A i ((fineMK p D n L).hcell A i a) =
      (sourceMap le_rfl (d.map n)).hcell A i a := by
  have e : (fineSpec d n L).arrow.comp (fineMK p D n L).arrow =
      (sourceMap (le_refl L) (d.map n)).arrow := by
    rw [← TrayCoeffs.Map.comp_arrow]
    unfold fineSpec fineMK
    erw [Chart.comp_UBmap _ _ _ le_rfl (spec_chart_id d n) le_rfl (quotient_pre p D n).symm]
    exact Chart.UBmap_arrow_congr rfl (spec_mk d n)
  exact TrayCoeffs.Map.triangle e a

variable [Fact p.Prime] [Tray.Poincare.{0}] (hc : HasCoord (Fam D))

omit [Tray.Poincare.{0}] in
lemma safe (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (n L) :
    (PDBase.basic (Stage p R n)).tray.Safe L :=
  (PDBase.basic (Stage p R n)).tray_safe.mpr fun _ =>
    ⟨N p n, pow_pos (Fact.out (p := p.Prime)).pos _,
      (Nat.cast_pow ..).trans (ModPower.pow_eq_zero ..)⟩

include hc in
lemma exists_voucher (x : H D A i) (n L) :
    ∃! t : (fine p D n L).hcell A i,
      Supplies (d.cut A i n x) ((fineSpec d n L).hcell A i t) :=
  ((basic_bijective (d.coord hc n) (safe p R n L) A i).comp
    (fineSpec_bijective d n L A i)).existsUnique _

/-- The class of x in fine U of the quotient. -/
def voucher (x : H D A i) (n L) : (fine p D n L).hcell A i :=
  (exists_voucher d hc x n L).exists.choose

lemma voucher_spec (x : H D A i) (n L) :
    Supplies (d.cut A i n x) ((fineSpec d n L).hcell A i (voucher d hc x n L)) :=
  (exists_voucher d hc x n L).exists.choose_spec

lemma voucher_eq (x : H D A i) {t : (fine p D n L).hcell A i}
    (h : Supplies (d.cut A i n x) ((fineSpec d n L).hcell A i t)) :
    t = voucher d hc x n L :=
  (exists_voucher d hc x n L).unique h (voucher_spec d hc x n L)

lemma voucher_lower (le : L' ≤ L) (h : m ≤ n) (x : H D A i) :
    (fineLower p D le h).hcell A i (voucher d hc x n L) =
      voucher d hc x m L' := by
  apply voucher_eq
  rw [fineSpec_lower, ← d.down_hcell h]
  exact (voucher_spec d hc x n L).map le _

lemma Supplies.voucher {x : H D A i} {a : (source D L).hcell A i} (h : Supplies x a)
    (n : ℕ) :
    (fineMK p D n L).hcell A i a = voucher d hc x n L := by
  apply voucher_eq
  rw [fineSpec_mk]
  exact h.map le_rfl _

end Fine

end Deep.Crys.Relay

/-! ## Frobenius of coefficients -/

section

variable (p : ℕ) [Fact p.Prime]

lemma PLRing.frob_nat {B C : PLRing} (h : (p : B.A) = 0) (k : (p : C.A) = 0)
    (f : B.Hom C) :
    (frob p k).comp f = f.comp (frob p h) :=
  Hom.ext (RingHom.ext fun x => by simp) (MonoidHom.ext fun m => by simp)

namespace PLRingSh

variable {X : Site} {Y : Site} {P : PLRingSh X} {Q : PLRingSh Y}

def frob (h : ∀ x, (p : P.A x) = 0) : P.Hom P :=
  Map.ofStalk (fun x => PLRing.frob p (h x))
    (fun U s hs => by
      change P.A.Good (s ^ (p ^ 1))
      induction (p ^ 1) with
      | zero => rw [pow_zero]; exact P.A.good_one
      | succ n ih => rw [pow_succ]; exact P.A.good_mul ih ((Map.id P).ring.good hs))
    (fun _ _ hs => PrelogSh.good_pow ((Map.id P).log.good hs) p)

lemma frob_nat {g : Geom Y X}
    (h : ∀ x, (p : P.A x) = 0) (k : ∀ y, (p : Q.A y) = 0) (f : Map P Q g) :
    (frob p k).arrow.comp f.arrow = f.arrow.comp (frob p h).arrow := by
  rw [← Map.post_arrow, ← Map.pre_arrow]
  exact congrArg Map.arrow (Map.ext_stalk fun y => PLRing.frob_nat p (h _) (k y) _)

end PLRingSh

namespace PLRingCoeffs
variable {J : Type*} [Category* J] {X Y : Sites J}
    {P : PLRingCoeffs X} {Q : PLRingCoeffs Y}

def Kills (P : PLRingCoeffs X) : Prop := ∀ j x, (p : (P.obj j).A x) = 0

def frob (h : P.Kills p) : P.Hom P where
  app j := PLRingSh.frob p (h j)
  naturality _ := (PLRingSh.frob_nat p _ _ _).symm

lemma frob_nat {g : Y.Map X}
    (h : P.Kills p) (k : Q.Kills p) (f : Map g P Q) :
    f.post (frob p k) = f.pre (frob p h) :=
  Map.ext (funext fun j => PLRingSh.Map.arrow_injective (by
    erw [Map.post_app, Map.pre_app, PLRingSh.Map.post_arrow, PLRingSh.Map.pre_arrow]
    exact PLRingSh.frob_nat p (h j) (k j) (f.app j)))

lemma frob_nat_arrow {g : Y.Map X}
    (h : P.Kills p) (k : Q.Kills p) (f : Map g P Q) :
    (frob p k).arrow.comp f.arrow = f.arrow.comp (frob p h).arrow := by
  rw [← Map.post_arrow, frob_nat p h k, Map.pre_arrow]

lemma Chart.post_frob {B : PLRing} (c : Chart B P) (h : P.Kills p) (k : (p : B.A) = 0) :
    c.post (frob p h) = c.pre (PLRing.frob p k) :=
  Chart.ext (funext fun j => PLRingSh.Chart.ext
    (funext fun x => PLRing.frob_nat p k (h j x) ((c.app j).stalk x)))

end PLRingCoeffs

lemma LogSch.frob_pl {S : LogSch} (h : S.IsMod p)
    (k : ∀ x, (p : S.X.Os x) = 0) :
    (frob p h).pl.arrow = (PLRingSh.frob p (P := S.PL) k).arrow := by
  refine PLRingSh.Arrow.ext ?_ fun x => heq_of_eq ?_
  · exact TopSite.geom_ext (fun _ => rfl)
  · change (frob p h).stalkMap x = PLRing.frob p (k x)
    refine PLRing.Hom.ext (RingHom.ext fun y => ?_) rfl
    exact (S.X.frobenius_stalkMap p h x y).trans (PLRing.frob_ring p (B := S.stalk x) (k x) y).symm

end

/-! ## Coarsening and compatibility with crystalline operations -/

namespace Deep.Crys.Relay

open PLRingCoeffs LogFam

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
variable {J : Type} [SmallCategory J]
variable {A : Cell J} {i : ℤ}

abbrev red (n) := down p R (Nat.zero_le n)

abbrev data (n) : Data (Stage p R n) (Stage p R 0) :=
  Data.thick (ModPower.isNilpotent ..) (red p R n)
    (ModPower.down_surjective p _) ((ModPower.ker_down ..).trans (pow_one _))

abbrev base (n) := (data p R n).base

abbrev pd (n) : PDBase (Prelog.units (Stage p R n)).bundle :=
  (base p R n).pdb

lemma pd_π (n) : (pd p R n).π = (p : Stage p R n) :=
  MainPD.canon_π (ModPower.isNilpotent ..)

lemma pd_pd (n) :
    (pd p R n).pd = MainPD.canon (ModPower.isNilpotent p R (n + 1)) := rfl

variable {R} (D : J ⥤ SchFT R)

abbrev coarseChart (n) := (quotientChart p D 0).pre (u (red p R n))

omit [Fact p.Prime] in
lemma kills : (Q p D 0).Kills p := fun j x => by
  have h := (P D).modN_kill (N p 0) j x
  rw [show (p : ((Q p D 0).obj j).A x) = (N p 0 : ℕ) by exact congrArg _ (pow_one p).symm]
  exact h

lemma valid (n) : (coarseChart p D n).Valid (pd p R n) :=
  Chart.valid _ _ ((P D).modN_isLog _) (fun j x => by
    rw [pd_π, map_natCast]; exact kills p D j x)

/-- U with coarse base `Stage`, on the fixed site. -/
abbrev coarse (n) := (valid p D n).univ ⊤

omit [Fact p.Prime] in
lemma coarsen_chart (n) :
    (quotientChart p D n).post (lower p D (Nat.zero_le n)) =
      (coarseChart p D n).pre (.id _) := by
  rw [Chart.pre_id]
  exact lower_chart p D _

abbrev coarsen (n) : (fine p D n ⊤).Hom (coarse p D n) :=
  (quotientChart p D n).valid_basic.map (valid p D n) le_rfl
    (PDBase.map_of_zero _ _ rfl (.id _)) (lower p D (Nat.zero_le n)) (coarsen_chart p D n)

variable {p D} (d : Tower p D)

abbrev model (n) : Model (base p R n) (Fam (d.diag n)) where
  special := Fam (d.diag 0)
  ι := d.down (Nat.zero_le n)
  bc := (d.bc 0).of_right (d.bc n)
    (by
      change LogSch.unitsMap (Sp.map (red p R n)) ≫ _ = _
      rw [← LogSch.unitsMap_comp, ← Sp.map_comp]
      rfl)
    (d.down_hom _)
  cancel _ := LogSch.units_isCancel _

lemma coarse_spec (n) :
    (coarseChart p D n).post (spec d 0) = (model d n).spChart := by
  rw [coarseChart, ← Chart.post_pre, spec_chart, Model.spChart]
  change _ = ((LogSch.unitsChart (Stage p R n)).pull
    (LogSch.unitsMap (Sp.map (red p R n)))).fam _
  rw [LogSch.Hom.pull_unitsChart]
  rfl

lemma coarse_spec_id (n) :
    (coarseChart p D n).post (spec d 0) = (model d n).spChart.pre (.id _) :=
  (coarse_spec d n).trans (Chart.pre_id _).symm

abbrev coarseSpec (n) : TrayCoeffs.Map (d.map 0).sitesMap (coarse p D n) (model d n).crystal :=
  (valid p D n).map (model d n).valid le_rfl (pd p R n).map_id (spec d 0)
    (coarse_spec_id d n)

lemma coarseSpec_bijective (n) (A : Cell J) (i : ℤ) :
    Function.Bijective ((coarseSpec d n).hcell A i) :=
  spec_bijective d (valid p D n) (model d n).valid (coarse_spec d n) ⊤ A i

abbrev ofFine (n) : TrayCoeffs.Map (model d n).ι.sitesMap
    (source (d.diag n) ⊤) (model d n).crystal :=
  (model d n).ofFine (PDBase.basic (Stage p R n)) rfl

lemma coarseSpec_coarsen_arrow (n) :
    (coarseSpec d n).arrow.comp (coarsen p D n).arrow =
      (ofFine d n).arrow.comp (fineSpec d n ⊤).arrow := by
  rw [← TrayCoeffs.Map.comp_arrow, ← TrayCoeffs.Map.comp_arrow]
  unfold coarseSpec coarsen ofFine Model.ofFine fineSpec Chart.UBmap
  erw [Chart.Valid.comp_map (h := coarsen_chart p D n) (h' := coarse_spec_id d n),
    Chart.Valid.comp_map (h := spec_chart_id d n) (h' := (model d n).reduction.comm)]
  apply Chart.Valid.map_arrow_congr
  · rfl
  · rw [Map.comp_arrow, Map.comp_arrow]
    exact spec_down d _

variable (r : Power p R) (D)

abbrev psi (n) := (r.pad (n + 1)).φ

lemma psi_pd (n) :
    (pd p R n).Map (pd p R n) (u (psi r n)) :=
  MainPD.canon_compatible (psi r n) (ModPower.isNilpotent p _ _) (ModPower.isNilpotent ..)

lemma p_mem (n) : (p : Stage p R n) ∈ (data p R n).pd.ideal := by
  change _ ∈ (pd p R n).pd.ideal
  rw [pd_pd, MainPD.canon_ideal]
  exact Ideal.subset_span rfl

abbrev lift (n) : (base p R n).Lift p :=
  (data p R n).lift (p_mem n) (psi r n) (psi_pd r n)
    (fun x => Ideal.mem_of_dvd _ ((r.pad _).modp x) (p_mem n))

omit [Fact p.Prime] in
lemma zeroStage : (p : Stage p R 0) = 0 := ModPower.natCast_eq_zero ..

lemma frob_red (n) :
    (PLRing.frob p (B := (Prelog.units (Stage p R 0)).bundle) zeroStage).comp (u (red p R n)) =
      (u (red p R n)).comp (u (psi r n)) := by
  have e (x) : red p R n (psi r n x) = red p R n x ^ p := by
    have h := map_dvd (red p R n) ((r.pad (n + 1)).modp x)
    rwa [map_natCast, zeroStage, zero_dvd_iff, map_sub, map_pow, sub_eq_zero] at h
  refine PLRing.Hom.ext (RingHom.ext fun x => (PLRing.frob_ring p
    (B := (Prelog.units (Stage p R 0)).bundle) zeroStage _).trans (e x).symm)
    (MonoidHom.ext fun m => Units.ext (e m.val).symm)

lemma phi_chart (n) :
    (coarseChart p D n).post (frob p (kills p D)) =
      (coarseChart p D n).pre (u (psi r n)) := by
  rw [coarseChart, ← Chart.post_pre, Chart.post_frob _ _ _ zeroStage,
    Chart.pre_pre, Chart.pre_pre, frob_red r n]

/-- Frobenius on coarse U. -/
abbrev phi (n) : (coarse p D n).Hom (coarse p D n) :=
  (valid p D n).map (valid p D n) le_rfl (psi_pd r n) (frob p (kills p D)) (phi_chart D r n)

variable {D}

omit [Fact p.Prime] in
lemma spec_kills : (P (d.diag 0)).Kills p := fun j x =>
  (map_natCast (((chart (d.diag 0)).app j).stalk x).ring p).symm.trans
    ((congrArg _ zeroStage).trans (map_zero _))

abbrev psiMap (n) := (lift r n).map (model d n)

lemma psiMap_pl (n) :
    (psiMap d r n).sp.plsMap.arrow = (frob p (spec_kills d)).arrow :=
  Arrow.ext (funext fun j =>
    LogSch.frob_pl p ((lift r n).modp.map (((model d n).special).obj j).π) (spec_kills d j))

lemma coarseSpec_phi (n) :
    (coarseSpec d n).arrow.comp (phi D r n).arrow =
      (psiMap d r n).crystal.arrow.comp (coarseSpec d n).arrow := by
  erw [← TrayCoeffs.Map.comp_arrow, ← TrayCoeffs.Map.comp_arrow,
    coarseSpec, phi, Model.Map.crystal,
    Chart.Valid.comp_map (h := phi_chart D r n) (h' := coarse_spec_id d n),
    Chart.Valid.comp_map (h := coarse_spec_id d n)]
  apply Chart.Valid.map_arrow_congr
  · rfl
  · rw [Map.comp_arrow, Map.comp_arrow, psiMap_pl]
    exact (frob_nat_arrow ..).symm

variable [Tray.Poincare.{0}] (hc : HasCoord (Fam D))

def cEval (n) (A : Cell J) (i : ℤ) : (coarse p D n).hcell A i →+ H (d.diag n) A i :=
  ((model d n).eval A i).comp ((coarseSpec d n).hcell A i)

include hc in
lemma cEval_bijective (n) (A : Cell J) (i : ℤ) :
    Function.Bijective (cEval d n A i) :=
  ((model d n).eval_bijective (d.coord hc n) A i).comp (coarseSpec_bijective d n A i)

lemma cEval_coarsen (n) (a : (fine p D n ⊤).hcell A i) :
    cEval d n A i ((coarsen p D n).hcell A i a) =
      (sourceEval (d.diag n)).hcell A i ((fineSpec d n ⊤).hcell A i a) := by
  rw [cEval, AddMonoidHom.comp_apply, TrayCoeffs.Map.square (coarseSpec_coarsen_arrow d n)]
  exact (model d n).eval_ofFine (PDBase.basic (Stage p R n)) rfl _

lemma cEval_phi (n) (a : (coarse p D n).hcell A i) :
    cEval d n A i ((phi D r n).hcell A i a) =
      comparisonOp.frob (r.pad (n + 1)) (d.coord hc n) A i (cEval d n A i a) := by
  rw [comparisonOp.frob_eq (r.pad (n + 1)) _ (data p R n)
      (MainPD.canon_compatible ..) (lift r n) rfl,
    cEval, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    TrayCoeffs.Map.square (coarseSpec_phi d r n)]
  exact (comparisonOp_abs_eval (lift r n) (model d n) (d.coord hc n) _).symm

abbrev coarseVoucher (x : H D A i) (n) :=
  (coarsen p D n).hcell A i (voucher d hc x n ⊤)

lemma cEval_coarseVoucher (x : H D A i) (n) :
    cEval d n A i (coarseVoucher d hc x n) = d.cut A i n x :=
  (cEval_coarsen d n (voucher d hc x n ⊤)).trans (voucher_spec d hc x n ⊤).eval

/-- In coarse U the voucher classes respect Frobenius. -/
lemma phi_coarseVoucher (g : AbsPhi comparisonOp r D A i) (x) (n) :
    (phi D r n).hcell A i (coarseVoucher d hc x n) = coarseVoucher d hc (g.φ x) n := by
  apply (cEval_bijective d hc _ _ _).injective
  rw [cEval_phi d r hc, cEval_coarseVoucher, cEval_coarseVoucher, g.reduce_cut hc]

end Deep.Crys.Relay

end OAI.NumberTheory.Transcendence
