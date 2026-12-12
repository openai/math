module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Transport
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtFibers
import OAI.NumberTheory.Transcendence.MumfordTate.J.DepthBasic
import OAI.NumberTheory.Transcendence.MumfordTate.A.RoundIntegral
import OAI.NumberTheory.Transcendence.Geo.Betti.IntegralGL

/-!
# Arithmetic transport matrices

Uses/adapts this project throughout.
In particular adapting `IteratedPeriods.EtalePathMatrixProof`,
`PeriodSystems.EtaleLatticeComparison`,
`IteratedPeriods/PhaseMinimization/Palais/TrellisProof`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Module

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.MetricVelocity
open Cell OAI.NumberTheory.Transcendence.IteratedPeriods IteratedPeriods.Etale Arch Deep

variable {S : Scheme.{0}} {X : Cell (SFT S)} {x y : S.pt ℂ} {n : Type}
    (hX : LisseCohomology X) (p : ℕ) [Fact p.Prime] (i : ℤ)

local notation "idC" => Sp.pt (RingHom.id ℂ)

public lemma tr_lift [ArtinKit]
    {z : S.GeomPt}
    (e : EtEmbedding z (toGeomPt x)) (h : z.hom.pt (Sp.pt e.hom) = x)
    (l : X.Leg z) (r : X.Leg (toGeomPt x)) (v) :
    (hX.transportTower p i l r e.path).rat (l.arrow.etLift p i h v) =
      r.arrow.etLift p i (pt_idC x) v := by
  have k : (Sp.map e.hom).pt idC = Sp.pt e.hom := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    rfl
  rw [hX.transportTower_embedding p i l r e _ (l.cart.lift_base _ _ e.comm)]
  refine (Along.pullET_etLift _ _ e.comm p i k h v).trans ?_
  rw [l.cart.lift_comp']

public abbrev baseLeg (X : Cell (SFT S)) (x : S.pt ℂ) : X.Leg (toGeomPt x) :=
  ⟨_,_,X.isCart_bc _⟩

section
variable {x y : S.GeomPt}

private lemma bij (l : X.Leg x) (r : X.Leg y) (q : EtPath x y) (j) :
    Function.Bijective ((hX.transportTower p i l r q).f j) :=
  (hX.transportHet _ i l r q).bijective

public lemma rat_bij (l : X.Leg x) (r : X.Leg y) (q : EtPath x y) :
    Function.Bijective (hX.transportTower p i l r q).rat :=
  ATower.Hom.rat_bijective _ (bij hX p i l r q)

private def ride (l : X.Leg x) (r : X.Leg y) (q : EtPath x y) :=
  LinearEquiv.ofBijective _ (rat_bij hX p i l r q)

public lemma ride_trans {z : S.GeomPt} (l : X.Leg x) (m : X.Leg y) (r : X.Leg z)
    (q : EtPath x y) (q' : EtPath y z) (v) :
    (hX.transportTower p i l r (q.trans q')).rat v =
      (hX.transportTower p i m r q').rat ((hX.transportTower p i l m q).rat v) := by
  rw [hX.transportTower_trans p i l m, ATower.Hom.comp_rat, LinearMap.comp_apply]

end

variable [ArtinKit]

public def axes (a : Basis n ℚ (X.HB x ℚ i)) (l : X.Leg (toGeomPt x)) :
    Basis n ℚ_[p] (l.cell.ET p i) :=
  (l.cart.isBC_etLift p i (pt_idC x)).basis a

public lemma axes_apply (a : Basis n ℚ (X.HB x ℚ i)) (l : X.Leg (toGeomPt x)) (j) :
    axes p i a l j = struck p i a l j :=
  (l.cart.isBC_etLift p i (pt_idC x)).basis_apply a j

public lemma axes_integral {a : Basis n ℚ (X.HB x ℚ i)} (ha : X.IntegralBasis _ _ a)
    (l : X.Leg (toGeomPt x)) :
    IntegralBasis (l.cell.etTower p i).toRat (axes p i a l) :=
  l.cart.etLift_integral p i (pt_idC x) ha _ (axes_apply p i a l)

variable (a : Basis n ℚ (X.HB x ℚ i)) (b : Basis n ℚ (X.HB y ℚ i))

public lemma struck_refl (l r : X.Leg (toGeomPt x)) (j) :
    (hX.transportTower p i l r (.refl _)).rat (struck p i a l j) = struck p i a r j := by
  rw [← EtEmbedding.id_path]
  exact tr_lift hX p i (EtEmbedding.id (toGeomPt x)) (pt_idC x) l r (a j)

public lemma struck_basis (l : X.Leg (toGeomPt x)) :
    FormsBasis ℚ_[p] (struck p i a l) :=
  ⟨axes p i a l, funext (axes_apply p i a l)⟩

variable [DecidableEq n] [Fintype n]

private lemma reads_gl (q : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath x y)
    (l : X.Leg (toGeomPt x)) (r : X.Leg (toGeomPt y)) :
    Reads hX p i a b q
      (LinearEquiv.toGL (axes p i a l) (axes p i b r) (ride hX p i l r q)) := by
  intro l' r'
  rw [LinearEquiv.val_toGL]
  refine ((Expresses.toMatrix ..).map ((hX.transportTower p i r r' (.refl _)).rat)).congr ?_ ?_
  · intro j
    rw [axes_apply]
    change (hX.transportTower p i r r' _).rat ((hX.transportTower p i l r q).rat _) =
      (hX.transportTower p i l' r' q).rat (struck p i a l' j)
    rw [← struck_refl hX p i a l l', ← ride_trans, ← ride_trans,
      Site.FPath.refl_trans, Site.FPath.trans_refl]
  · intro j
    rw [axes_apply, struck_refl]

public lemma reads_stroke (q : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath x y) :
    Reads hX p i a b q (stroke hX p i a b q) :=
  @Classical.epsilon_spec _ (Reads hX p i a b q)
    ⟨_,reads_gl hX p i a b q (baseLeg X x) (baseLeg X y)⟩

private lemma reads_eq (q : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath x y) (g : GL n ℚ_[p]) :
    Reads hX p i a b q g ↔ g = stroke hX p i a b q :=
  ⟨fun h => Units.ext ((h (baseLeg X x) (baseLeg X y)).unique
    (reads_stroke ..) (struck_basis ..).linearIndependent), by rintro rfl; exact reads_stroke hX p i a b q⟩

private lemma stroke_eq (q : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath x y)
    (l : X.Leg (toGeomPt x)) (r : X.Leg (toGeomPt y)) :
    stroke hX p i a b q =
      LinearEquiv.toGL (axes p i a l) (axes p i b r) (ride hX p i l r q) :=
  ((reads_eq ..).mp (reads_gl hX p i a b q l r)).symm

private lemma refl : stroke hX p i a a (.refl _) = 1 :=
  ((reads_eq ..).mp (fun l r =>
    (Expresses.one _).congr_left fun j => (struck_refl hX p i a l r j).symm)).symm

private lemma trans {z : S.pt ℂ} (c : Basis n ℚ (X.HB z ℚ i))
    (q : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath x y) (r : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath y z) :
    stroke hX p i a c (q.trans r) =
      stroke hX p i b c r * stroke hX p i a b q := by
  rw [stroke_eq _ _ _ _ _ _ (baseLeg ..) (baseLeg ..),
      stroke_eq _ _ _ _ _ _ (baseLeg ..) (baseLeg ..),
      stroke_eq _ _ _ _ _ _ (baseLeg ..) (baseLeg ..), ← LinearEquiv.toGL_trans]
  exact congrArg _ (LinearEquiv.ext (ride_trans hX p i _ (baseLeg ..) _ q r))

/-- In integral bases we get continuous integral matrices directly.
Cf. Registrar matrix and loop. -/
private lemma whole (ha : X.IntegralBasis _ _ a) (hb : X.IntegralBasis _ _ b) :
    ∃ ρ : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath x y → GL n ℤ_[p], Continuous ρ ∧
      ∀ q, GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (ρ q) = stroke hX p i a b q := by
  let l := baseLeg X x
  let r := baseLeg X y
  have hl := axes_integral p i ha l
  have hr := axes_integral p i hb r
  choose ρ hρ using fun q : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath x y => hl.exists_GL hr _
    ((hX.transportTower p i l r q).lim_bijective (bij hX p i l r q)).surjective (ride hX p i l r q)
    (fun _ => (ATower.Hom.rat_toRat ..).symm)
  refine ⟨ρ, ?_, fun q => (hρ q).trans (stroke_eq ..).symm⟩
  have coords q z : (ρ q).val *ᵥ hl.coords z =
      hr.coords ((hX.transportTower p i l r q).lim z) :=
    hl.mulVec_coords hr _ (congrArg Units.val (hρ q)) (ATower.Hom.rat_toRat ..).symm
  refine continuous_iff_continuousAt.mpr fun q => tendsto_div_nhds_one_iff.mp ?_
  refine (OAI.NumberTheory.Transcendence.MumfordTate.J.depth_basis ⟨p,Fact.out⟩ n).tendsto_right_iff.mpr fun k _ => ?_
  filter_upwards [hX.continuous_transportTower p i l r q k] with v hv
  change OAI.NumberTheory.Transcendence.MumfordTate.J.redPow ⟨p,Fact.out⟩ k (ρ v / ρ q) = 1
  rw [map_div, div_eq_one]
  refine Units.ext (Matrix.ext fun i' j => ?_)
  obtain ⟨z,hz⟩ := hl.coords_surjective (Pi.single j 1)
  have entry q : hr.coords ((hX.transportTower p i l r q).lim z) i' = (ρ q).val i' j := by
    rw [← coords, hz]
    simp
  change PadicInt.toZModPow k ((ρ v).val i' j) = PadicInt.toZModPow k ((ρ q).val i' j)
  obtain ⟨t,ht⟩ := hv z
  rw [← entry, ← entry, ← sub_eq_zero, ← map_sub, ← Pi.sub_apply, ← map_sub, ← ht,
    map_nsmul, Pi.smul_apply, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

omit [DecidableEq n] [Fintype n] in
include a in
public lemma exists_integral :
    ∃ c : Basis n ℚ (X.HB x ℚ i), X.IntegralBasis x i c := by
  obtain ⟨_,b,hb⟩ := X.exists_integralBasis x i
  exact ⟨_,hb.reindex (b.indexEquiv a)⟩

private lemma cont : Continuous (stroke hX p i a b) := by
  obtain ⟨c,hc⟩ := exists_integral i a
  obtain ⟨d,hd⟩ := exists_integral i b
  obtain ⟨ρ,h,e⟩ := whole hX p i c d hc hd
  have hm : Continuous (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (n := n)) :=
    Units.continuous_map (continuous_id.matrix_map continuous_subtype_val)
  refine (((continuous_const (y := stroke hX p i d b (.refl _))).mul
    (hm.comp h)).mul (continuous_const (y := stroke hX p i a c (.refl _)))).congr ?_
  intro q
  simp only [Pi.mul_apply, Function.comp_apply, e, ← trans, Site.FPath.trans_refl, Site.FPath.refl_trans]

section
variable {T : Scheme.{0}} {Y : Cell (SFT T)} {z w : T.pt ℂ}
    {f : T ⟶ S} {u : Y.Along X f} (hu : u.IsCart)

private abbrev relay {z : T.GeomPt} (l : Y.Leg z) : X.Leg (z.push f) where
  cell := l.cell
  arrow := l.arrow.comp u
  cart := l.cart.comp hu

omit [ArtinKit] in
private lemma change_tr {z w : T.GeomPt} (hY : LisseCohomology Y) (l : Y.Leg z) (r : Y.Leg w)
    (q : EtPath z w) :
    hY.transportTower p i l r q =
      hX.transportTower p i (relay hu l) (relay hu r) ((EtSite.map f).sendPath q) := by
  -- Cf. TrellisProof.
  have e := hX.transportTower_along p i (relay hu l) (relay hu r) hY
    (z.taut f) (w.taut f) q l r u
    (.id _) (by simp [Along.id, relay, Along.comp])
    (.id _) (by simp [Along.id, relay, Along.comp])
  rw [Along.pullEtTower_id, Along.pullEtTower_id, ATower.Hom.comp_id,
    ATower.Hom.id_comp, OverPoint.Lift.pushPath_taut] at e
  exact e

omit [DecidableEq n] [Fintype n] [ArtinKit] in
private lemma relay_struck {a : Basis n ℚ (X.HB (f.pt z) ℚ i)}
    {c : Basis n ℚ (Y.HB z ℚ i)} (ha : ∀ j, u.pullB ℚ i rfl (a j) = c j)
    (l : Y.Leg (toGeomPt z)) :
    struck p i a (relay hu l) = struck p i c l := by
  funext j
  exact (l.arrow.etLift_comp' u rfl p i (pt_idC z) rfl (a j)).trans (congrArg _ (ha j))

end

public theorem of_prerequisites : Rules where
  reads hX p _ i _ _ _ a b q g := reads_eq hX p i a b q g
  trans hX p _ i _ _ _ a b c q r := trans hX p i a b c q r
  refl hX p _ i _ _ _ a := refl hX p i a
  continuous hX p _ i _ _ _ a b := cont hX p i a b
  integral hX p _ i _ _ _ a b ha hb q := by
    obtain ⟨_,_,e⟩ := whole hX p i a b ha hb
    exact ⟨_,e q⟩
  pull hX hY p _ i _ _ _ f u hu x y _ _ e d a b c k ha hb q := by
    subst x y
    refine ((reads_eq ..).mp (fun l r => ?_)).symm
    have h := reads_stroke hX p i a b (OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath f rfl rfl q) (relay hu l) (relay hu r)
    rw [relay_struck p i hu ha, relay_struck p i hu hb] at h
    rw [change_tr hX p i hu hY]
    exact h

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.MetricVelocity
