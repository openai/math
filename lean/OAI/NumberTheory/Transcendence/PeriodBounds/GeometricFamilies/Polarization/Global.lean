module

import OAI.NumberTheory.Transcendence.Geo.Deligne.Faithful
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Full
public import OAI.NumberTheory.Transcendence.GeometricPeriods.GermGeometry.PrincipalCover
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FilteredComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Polarization.Local
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Variation
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Generators
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Frames
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonGermTheory
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ConjugateRealizationTheory
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Pullbacks
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.Companion
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffinePlotLoops
public import OAI.NumberTheory.Transcendence.IteratedPeriods.CompactificationAdmissibility
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.RefinedSpreads
import OAI.NumberTheory.Transcendence.Geo.Limit.Base
import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong
public import OAI.NumberTheory.Transcendence.IteratedPeriods.CompactificationGenerators
import OAI.NumberTheory.Transcendence.Geo.Gauge.Restriction
import OAI.NumberTheory.Transcendence.Groups.RSys.Weaken
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Gauge
public import OAI.NumberTheory.Transcendence.Geo.Limit.BasicFacts

/-!
# Finishing polarization; also a market supply lemma

Use earlier fiber dictionary, framed geometry and
charting. Thus graded polarization from local
spools. Also the standalone smooth-projective lemma.
Reuses/adapts the project throughout.
-/

public noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

open MarkedSystems Groups Cell OAI.NumberTheory.Transcendence.IteratedPeriods
namespace GradedPolarizationLaws

variable {p : ℕ} [Fact p.Prime] {H : Hall}
  {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

section

variable (X : Panel p H n) (Y : Panel p H m) (x : H.Mark) (K : IntermediateField ℚ ℂ)

lemma arch_sum : arch (X.sum Y) x K = (arch X x K).sum (arch Y x K) :=
  RSys.ext (map_inv glSum (X.P x, Y.P x)).symm (funext ((X.fiber x).sum_action (Y.fiber x)))

lemma arch_tensor : arch (X.tensor Y) x K = (arch X x K).tens (arch Y x K) :=
  RSys.ext (map_inv glTens (X.P x, Y.P x)).symm (funext ((X.fiber x).tens_action (Y.fiber x)))

lemma arch_dual : arch X.dual x K = (arch X x K).dual :=
  RSys.ext (map_inv glDual (X.P x)).symm (funext (X.fiber x).dual_action)

lemma arch_tate (i : ℤ) : arch (Panel.tate p H i) x K = (archTate K).linePow i := by
  refine RSys.ext ?_
    (funext fun z => (((archTate_tateAction K).linePow_hasMHS i).act z).symm)
  apply gl1.injective
  rw [RSys.linePow_P, map_zpow, gl1_archTate_P]
  change gl1 (GeneralLinearGroup.scalar Unit (tatePeriodUnit ^ (-i)))⁻¹ = _
  rw [← map_inv, _root_.zpow_neg, _root_.inv_inv]
  apply Units.ext
  rw [gl1_val, scalar_val]
  simp

end

-- From GeometricPeriods.ProductSystems.RadiusBounds.hom.
lemma isHom_arch (x : H.Mark) (K : IntermediateField ℚ ℂ)
    (h : ∀ r, H.eval x r ∈ K) {X : Panel p H n} {Y : Panel p H m} (f : X.Map Y) :
    (arch X x K).IsHom (arch Y x K) (f.β.map (algebraMap ℚ ℂ)) := by
  refine ⟨(MHS.isHom_iff.mp (f.morph x)).1, ?_, (MHS.isHom_iff.mp (f.morph x)).2⟩
  have e : (arch X x K).dR (arch Y x K) (f.β.map (algebraMap ℚ ℂ)) = f.dR.map (H.eval x) :=
    (RSys.dR_eq_iff ..).mpr (msq_inv (f.comm x).symm)
  rw [e]
  exact isRationalPoint_matrix_iff.mpr fun _ _ => isRationalPoint_iff_mem.mpr (h _)

open OAI.NumberTheory.Transcendence.Geo (hol_pt_comp)

private lemma geo_arch [Frames.PeriodBC] [OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed]
    {X : Panel p H n} (h : X.Geo) (x : H.Mark) :
    GeometricSystem (residue x) (arch X x (residue x)) := by
  obtain ⟨C,j,m,d,-,hm⟩ := h
  let K := residue x
  let σ := (H.eval x).codRestrict K (fun a => IntermediateField.subset_adjoin ℚ _ ⟨_,rfl⟩)
  let t := algebraMap K ℂ
  have e : (Sp.map σ).pt (Sp.pt t) = H.seat (H.loc x) := hol_pt_comp rfl
  obtain ⟨r,hb,-,eq⟩ := FitsPeriod.exists_frames (hm.period x) (C.isCart_bc _) e
  have eq' := FitsMHS.frames (hm.mhs x) (C.isCart_bc _) e r hb
  have ae : arch X x K = r.arch K := by
    unfold arch
    rw [eq, eq', inv_inv, r.mhs_action]
    rfl
  rw [ae]
  exact GeometricSystem.cell r .val

private lemma spool_arch [Frames.PeriodBC] [OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed] [GeometricSystemFacts]
    {X : Panel p H n} (h : X.DigitRing) (x : H.Mark) :
    GeometricSystem (residue x) (arch X x (residue x)) := by
  have ev (r : H.A) : H.eval x r ∈ residue x :=
    IntermediateField.subset_adjoin ℚ _ ⟨_,rfl⟩
  induction h with
  | geo h => exact geo_arch h x
  | tate i => rw [arch_tate]; exact (GeometricSystem.closed _).linePow (GeometricSystem.tate _) _
  | sum _ _ a b => rw [arch_sum]; exact GeometricSystem.sum a b
  | tensor _ _ a b => rw [arch_tensor]; exact GeometricSystem.tens a b
  | dual _ a => rw [arch_dual]; exact GeometricSystem.dual a
  | mono f hf _ a =>
    exact GeometricSystem.mono a (isHom_arch x _ ev f) ((f.β.injective_mulVec_map_iff _).mpr hf)
  | epi f hf _ a =>
    exact GeometricSystem.epi a (isHom_arch x _ ev f) ((f.β.surjective_mulVec_map_iff _).mpr hf)

/-- Premise in `GradedPolarizationLaws.local_spool`. -/
abbrev Warp (V : HodgeSystem p H n) : Prop :=
  ∀ x : H.Pt, ∃ (J : Hall) (f : Pass J H) (y : J.Pt) (P : Panel p J n),
    f.Principal ∧ f.pt y = x ∧ P.toHodgeSystem = V.pull f ∧ P.DigitRing

lemma warp_presented (P : Panel p H n) (h : P.Presented) : Warp P.toHodgeSystem :=
  fun x => ⟨_, .id H, x, P, .id, rfl, by simp, h.spool⟩

lemma warp_source [BettiMarkingLaws] [MarkedGeneratorLaws] [CohomologyFiberLaws] [GeometricPeriods.Tin]
    {V : HodgeSystem p H n} {X : Cell (SchFT H.A)} {i : ℤ}
    (h : Source X) (l : Marking H n X i) (k : l.DefinesRail V) :
    Warp V := by
  intro x
  obtain ⟨s,rfl⟩ := H.surjective x
  -- Frame on a principal chart around s.
  obtain ⟨J,f,rfl,hf,-,frames⟩ := oriel_frames (fun _ : Unit => h.compatible) (fun _ => l) s
  obtain ⟨Y,u,hY,hu⟩ := h.exists_pull (Sp.map f.ψ)
  obtain ⟨m,h'⟩ := BettiMarkingLaws.pull l f u hu
  obtain ⟨d⟩ := frames () u hu
  obtain ⟨P,pk,-⟩ := MarkedGeneratorLaws.panel p hY.compatible m d
  refine ⟨J,f,J.loc J.zero,P,hf,(f.loc_lift J.zero).symm,?_,.geo ⟨Y,_,m,d,hY,pk⟩⟩
  exact (MarkedGeneratorLaws.rail p hY.compatible m).unique pk.toDefinesRail (MarkedGeneratorLaws.rail_pull h.compatible hu h' k)

theorem satin_of_warp [GeometricPeriods.GermGeometry.Cove] [HodgeEstimate] [HorizontalClosure]
    [GeometricWeightTheory] [GeometricSystemFacts] [Frames.PeriodBC] [OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed]
    (V : HodgeSystem p H n) (h : V.Horizontal) (k : Warp V) (w : ℤ) : ∃ B, V.GradedPolarization w B := by
  obtain ⟨_,f,_,P,hf,-,eq,hp⟩ := k H.a
  exact satin V h f hf (GeometricPeriods.GermGeometry.Cove.covers f hf).1 P eq hp.sound (spool_arch hp) w

private lemma single_pure [OAI.NumberTheory.Transcendence.Geo.Mixed] {V : HodgeSystem p H n} {Y : SchFT H.A}
    [Smooth Y.π] [IsProjective Y.π] {i : ℤ}
    (l : Marking H n (.single Y) i) (k : l.DefinesRail V)
    (x : H.Mark) :
    (V.fiber x).W (i-1) = ⊥ ∧ (V.fiber x).W i = ⊤ := by
  have e : (Sp.map (H.eval x)).pt (Sp.pt (.id ℂ)) = H.seat (H.loc x) := hol_pt_comp rfl
  have : Smooth (SFT.baseChange Y (Sp.map (H.eval x))).π :=
    CategoryTheory.MorphismProperty.of_isPullback (Y.cart _).pb inferInstance
  have : IsProjective (SFT.baseChange Y (Sp.map (H.eval x))).π :=
    CategoryTheory.MorphismProperty.of_isPullback (Y.cart _).pb inferInstance
  have cart := Along.isCart_singleCart (Y.cart (Sp.map (H.eval x)))
  obtain ⟨w,-⟩ := k.mhs x _ _ e cart
  -- As Frames.arch_pure.
  constructor
  · rw [w, projective_W_bot _ _ _ (by omega), Submodule.comap_bot, LinearMap.ker_eq_bot]
    -- readout_bijective; directly cast_basis
    exact (cart.bijective_pullB ℂ i e).1.comp (cast_basis _).bijective_linearCombination.1
  · rw [w, projective_W_top _ _ _ le_rfl, Submodule.comap_top]

end GradedPolarizationLaws

theorem ProjectivePolarizations.of_prerequisites [BettiMarkingLaws] [MarkedGeneratorLaws] [CohomologyFiberLaws] [GeometricPeriods.Tin] [GriffithsVariation]
    [GeometricPeriods.GermGeometry.Cove] [HodgeEstimate] [HorizontalClosure] [GeometricWeightTheory] [GeometricSystemFacts]
    [OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed] [Frames.PeriodBC] [OAI.NumberTheory.Transcendence.Geo.Mixed] : ProjectivePolarizations where
  polar_single := by
    intro p _ H n _ _ V Y i h k l a
    have hs := Source.single (.compact Y)
    obtain ⟨B,b⟩ := GradedPolarizationLaws.satin_of_warp _ (GriffithsVariation.horizontal hs.compatible a)
      (GradedPolarizationLaws.warp_source hs l a) i
    exact ⟨_, GradedPolarizationLaws.glow b (GradedPolarizationLaws.single_pure l a)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

end

/-!
# From the market to the base field

HasReturnPackets of generators seen as gauges.
Reuses/adapts this project throughout.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GradedPolarizationLaws

open AlgebraicGeometry Cardinal Matrix Cell Groups OAI.NumberTheory.Transcendence.IteratedPeriods

-- This section adapts MixedTate.Nori.StableDiagramRealization
-- with OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.forget and CompactificationGenerator.

variable {K L : Type} [Field K] [Field L] [Algebra K L]

private lemma from_base [Spread.BasicFacts.{0}] [HBFinite]
    [Algebra.IsAlgebraic K L] (s : K →+* ℂ) (t : L →+* ℂ)
    (h : t.comp (algebraMap K L) = s) :
    IsNori t ≤ (IsNori s).Weaken ⊤ (Gauge.res _ h) := by
  refine RSys.Pred.generate_le ?_ ((tensorClosed_isNori s).weaken ..)
  rintro _ _ _ _ ⟨X,i,b,rfl⟩
  obtain ⟨Y,f,hf⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.forget (k := K) X
  let c : Y.BBasis s i _ := Module.finBasis ..
  exact ⟨FI.of _,_,isNori_gsys s c, .of_epi
    (Gauge.res_gsys h f i _ b)
    ((LinearMap.surjective_toMatrixOver_mulVec ..).mpr (hf _ _ h _))⟩

private lemma res_tate (s : K →+* ℂ) (t : L →+* ℂ)
    (h : t.comp (algebraMap K L) = s) :
    (GSys.tate s).restrict ⊤ (Gauge.res _ h) = GSys.tate t := by
  refine RSys.ext rfl (funext fun g => ?_)
  apply gl1.injective
  apply Units.ext
  rw [RSys.restrict_T, GSys.tate_gl1, GSys.tate_gl1, Gauge.res_chi]

attribute [local instance 2000] OreLocalization.instAlgebra in
/-- AffineCompactification generator supplied even if field is algebraic
over the rational-function field. -/
public theorem goods [Spread.BasicFacts.{0}] [HBFinite] (gen : CompactificationGenerator)
    [CharZero L] (tr : Algebra.trdeg ℚ L < ℵ₀) (s : L →+* ℂ)
    {m : Type} [DecidableEq m] [Fintype m] (X : GSys s m)
    (hx : IsNori s X) :
    ∃ (ι : Type) (_ : Fintype ι) (B : RationalPrincipalOpen ι) (M : AffineCompactification B.R) (n : ℕ) (d : B.R →+* L)
      (i : ℤ), Nonempty (M.family.Frame (Fin n)) ∧
    ∀ {Z : Cell (SchFT L)} (f : Z.Along M.cell (Sp.map d)), f.IsCart →
      ∀ {j : Type} [DecidableEq j] [Fintype j] (b : Z.BBasis s M.family.d j),
      X.Subquotient ((Z.gsys s M.family.d b).tens ((GSys.tate s).linePow i)) := by
  obtain ⟨u,h⟩ := exists_isTranscendenceBasis ℚ L
  let ι := u
  have : Finite ι := lt_aleph0_iff_finite.mp (h.cardinalMk_eq_trdeg.trans_lt tr)
  let : Fintype ι := Fintype.ofFinite _
  let k := IntermediateField.adjoin ℚ (Set.range (Subtype.val : ι → L))
  have : Algebra.IsAlgebraic k L := h.isAlgebraic_field
  -- As J.Master and Narrow.Mount
  let : Algebra (MvPolynomial ι ℚ) k :=
    (h.1.aevalEquivField.toAlgHom.toRingHom.comp (algebraMap _ _)).toAlgebra
  have : IsFractionRing (MvPolynomial ι ℚ) k := IsFractionRing.of_algEquiv
    { h.1.aevalEquivField with commutes' := fun _ => rfl }
  let t := s.comp (algebraMap k L)
  obtain ⟨_,Y,hY,sq⟩ := from_base t s rfl _ _ _ _ hx
  obtain ⟨B,M,n,i,-,frame,g⟩ := gen (ι := ι) t Y hY
  refine ⟨ι,inferInstance,B,M,n,(algebraMap k L).comp (B.genericHom k),i,frame,?_⟩
  intro Z f hf j _ _ b
  let A := M.cell.bch (Sp.map (B.genericHom k))
  have a := M.cell.isCart_bc (Sp.map (B.genericHom k))
  let c : A.BBasis t M.family.d _ := Module.finBasis ..
  have q := sq.trans ((g _ a c).1.restrict le_rfl _)
  rw [RSys.restrict_tateTwist, res_tate t s rfl] at q
  have e := a.isCart_lift hf _ (Sp.map_comp ..).symm
  have q := q.trans (.tateTwist _
    (.of_mono (Gauge.res_gsys rfl _ _ _ b)
      ((LinearMap.injective_toMatrixOver_mulVec ..).mpr (e.bijective_pullB ..).injective)) _)
  rw [RSys.tateTwist, RSys.lineTwist_eq_tens] at q
  exact q.trans (RSys.isomorphic_reindex _ _).symm.subquotient

open CategoryTheory Filter Module MarkedSystems

variable {p : ℕ} [Fact p.Prime] {H : Hall}
  {ι : Type} [Fintype ι] {B : RationalPrincipalOpen ι} {n : Type} [DecidableEq n] [Fintype n]

/-- Passing all lifted disk tests. -/
@[expose] public def Passing (X : Panel p H n) : Prop :=
  AdmissibleOnDisks (fun s a => H.loc s a) (arch X · ⊤)

section

-- Adapts PeriodRelations.W.ChenSmoothBar; cf. ProperFlags, Trunc
public lemma compact {R : Type} [CommRing R] (A : Cell (SchFT R))
    (hs : ∀ i, Smooth (A.X i).π) (hp : ∀ i, IsProjective (A.X i).π) :
    Compatible A := by
  let F := SnPair.openF (Sp R)
  let X (i : A.ι) := SnPair.compact (A.X i)
  let e (i : A.ι) : F.obj (X i) ≅ A.X i := Iso.refl _
  have sur (i j) : Function.Surjective (ZArrow.mapZ F (X := X i) (Y := X j)) := by
    intro z
    apply (FreeAbelianGroup.mem_range_map F.map z).mpr
    exact fun f _ => ⟨SnPair.compactMap (A := A.X i) (B := A.X j) f, rfl⟩
  exact ⟨_, ⟨A.liftIso F X e (fun i j => sur i j _)⟩⟩

def spot (d : B.R →+* H.A) : C(H.Mark,B.domain) where
  toFun s := B.ofHom ((H.eval s).comp d)
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun i => (Sol.continuous_iff _).mp H.loc.continuous (d (B.coordinate i))) _

omit [Fintype ι] in
lemma spot_eq (d : B.R →+* H.A) (s : H.Mark) :
    (Sp.map d).pt (H.seat (H.loc s)) = B.toPoint (spot d s) :=
  Geo.hol_pt_comp (B.evaluate_ofHom _).symm

lemma family_sheet [BettiMarkingLaws]
    (cal : FamilyCalibration) (X : CohomologyFamily B) (e : X.Frame n) {d : B.R →+* H.A}
    {Y : Cell (SchFT H.A)} {f : Along Y X.cell (Sp.map d)} (hf : f.IsCart)
    (h : Compatible Y) :
    ∃ (b : X.Sheet n (spot d)) (m : Marking H n Y X.d),
      ∀ s j, f.pullB ℚ X.d (spot_eq d s) (b.b s j) = m.b s j := by
  obtain ⟨z,-⟩ := ((cal X).well n).exists_integral e (spot d H.zero)
  obtain ⟨b,hb⟩ := X.exists_sheet (spot d) H.zero z
  obtain ⟨m,hm,-⟩ := BettiMarkingLaws.marking (BettiMarkingLaws.solid h) H.zero
    (z.map (hf.pullBEquiv ℚ X.d (spot_eq d H.zero)))
  refine ⟨b,m,fun s j => ?_⟩
  let u := PathConnectedSpace.somePath H.zero s
  rw [← b.travels ⟦u⟧, hb, CohomologyFamily.transportFrame_apply,
    ← BettiMarkingLaws.move (BettiMarkingLaws.solid h) m ⟦u⟧, hm, Basis.map_apply]
  exact f.pullB_trPath ℚ _ (BettiMarkingLaws.solid h) X.stiff
    (u.map (H.seat.comp H.loc).continuous) (u.map (spot d).continuous)
    (fun t => spot_eq d (u t)) (spot_eq d H.zero) (spot_eq d s) _

omit [Fintype ι] in
lemma spot_poly (d : B.R →+* H.A) (s : H.Mark) (i : ι) :
    (spot d s).val i = MvPolynomial.aeval (fun a => H.loc s a)
      (MvPolynomial.X (R := ℚ) (d (B.coordinate i))) := by
  rw [MvPolynomial.aeval_X]
  rfl

variable [BettiMarkingLaws] [MarkedGeneratorLaws] [GriffithsVariation] [Frames.PeriodBC] [OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed]

lemma family_panel (cal : FamilyCalibration) (X : CohomologyFamily B) (e : X.Frame n)
    {d : B.R →+* H.A} {Y : Cell (SchFT H.A)}
    {f : Along Y X.cell (Sp.map d)} (hf : f.IsCart) :
    ∃ (Q : Panel p H n) (m : Marking H n Y X.d) (e' : Basis n H.A (Y.HN X.d))
      (b : X.Sheet n (spot d)),
      m.DefinesPeriodFrame e' Q ∧ Q.Sound ∧
      ∀ s, arch Q s ⊤ = X.realization e (b.b s) := by
  have h := (compact X.cell X.good.smooth X.good.projective).pull hf
  obtain ⟨b,m,hm⟩ := family_sheet cal X e hf h
  obtain ⟨e',he⟩ := (cal X).frame e f hf (by simp)
  obtain ⟨Q,hQ,-⟩ := MarkedGeneratorLaws.panel p h m e'
  refine ⟨Q,m,e',b,hQ,GriffithsVariation.sound h hQ,fun s => ?_⟩
  -- Common frames in a single fiber.
  let g := Sp.map (H.eval s)
  have hg := Y.isCart_bc g
  have eg : g.pt (Sp.pt (.id ℂ)) = H.seat (H.loc s) := Geo.hol_pt_comp rfl
  obtain ⟨r,hb,hd,eq⟩ := FitsPeriod.exists_frames (hQ.period s) hg eg
  have ha : arch Q s ⊤ = r.arch ⊤ := by
    unfold arch
    rw [eq, FitsMHS.frames (hQ.mhs s) hg eg r hb, inv_inv, r.mhs_action]
    rfl
  rw [ha]
  refine ((cal X).well n).arch (hg.comp' hf _ (Sp.map_comp ..).symm)
    (x := spot d s) (h := (B.evaluate_ofHom ((H.eval s).comp d)).symm) ⟨fun j => ?_, fun j => ?_⟩
  · rw [← hd, he, Along.pullN_comp']
  · rw [← hb, Along.pullB_comp' _ _ eg (spot_eq d s), hm]

lemma market_panel (cal : FamilyCalibration) (ad : CompactificationAdmissibility)
    (M : AffineCompactification B.R) (e : M.family.Frame n)
    {d : B.R →+* H.A} {Y : Cell (SchFT H.A)}
    {f : Along Y M.cell (Sp.map d)} (hf : f.IsCart) :
    ∃ (Q : Panel p H n) (m : Marking H n Y M.family.d)
      (e' : Basis n H.A (Y.HN M.family.d)),
      m.DefinesPeriodFrame e' Q ∧ Q.Sound ∧ Passing Q := by
  obtain ⟨Q,m,e',b,h,s,r⟩ := family_panel (p := p) cal M.family e hf
  refine ⟨Q,m,e',h,s,?_⟩
  unfold Passing
  simp_rw [r]
  exact (ad M e b).of_poly
    (fun i => MvPolynomial.X (R := ℚ) (d (B.coordinate i)))
    (spot_poly d)

end

variable {k : IntermediateField ℚ ℂ}

open Spread in
public lemma descend [Calendar] {R : Type} [CommRing R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]
    (d : R →+* k) :
    ∀ᶠ E : Desk k in atTop, ∃ r : R →+* E.A, E.val.comp r = d := by
  have : LocallyOfFinitePresentation (Sp.map (algebraMap ℚ R)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance))
  apply SpreadSequence.eventually
  intro F
  have e : d.comp (algebraMap ℚ R) = (F.D 0).val.comp (algebraMap ℚ _) := Subsingleton.elim ..
  let a := Sp.map (algebraMap ℚ (F.D 0).A)
  let b := Sp.map d
  have w := F.tower.spec.descends_map
    (show (↑(0 : ℕ) : WithTop ℕ) ≠ ⊤ from WithTop.coe_ne_top) (Sp.map (algebraMap ℚ R)) a b
    ((Sp.map_comp ..).symm.trans (by rw [e]; exact Sp.map_comp ..))
  filter_upwards [tendsto_coe_stages.eventually w] with i hi
  obtain ⟨-,g,hg,-⟩ := hi
  refine ⟨Sp.pre g, Function.LeftInverse.injective Sp.pre_map ?_⟩
  rw [Sp.map_comp, Sp.map_pre g]
  exact hg

variable [IsAlgClosed k] [Calendar]
  [BettiMarkingLaws] [MarkedGeneratorLaws] [GriffithsVariation] [Frames.PeriodBC] [OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed]
  [Spread.BasicFacts.{0}] [HodgeCompanions]

/-- For a Nori system, a framed generator passing disk tests,
with its gauge companion; twists implicit in the conclusion. -/
public theorem peddle (cal : FamilyCalibration) (gen : CompactificationGenerator) (ad : CompactificationAdmissibility)
    (seat : ∀ E : Desk k, (Sp.map E.val).pt (Sp.pt (algebraMap k ℂ)) = E.seat (E.loc E.zero))
    (D : Desk k)
    (X : GSys (algebraMap k ℂ) n) (hx : IsNori _ X) :
    ∃ (E : Desk k), D ≤ E ∧ ∃ (m : Type) (_ : DecidableEq m) (_ : Fintype m)
      (Q : Panel p E m) (Y : GSys (algebraMap k ℂ) m) (i : ℤ),
      Q.Sound ∧ Passing Q ∧ Q.Companion E.zero Y ∧
      X.Subquotient (Y.tens ((GSys.tate _).linePow i)) := by
  have : Nonempty (Desk k) := ⟨D⟩
  obtain ⟨ι,_,B,M,j,d,i,⟨e⟩,g⟩ := goods gen ((Calendar.nonempty k).mp inferInstance) _ X hx
  obtain ⟨E,h,r,rfl⟩ := ((eventually_ge_atTop D).and (descend d)).exists
  have a := M.cell.isCart_bc (Sp.map r)
  obtain ⟨Q,l,_,q,s,p⟩ := market_panel (p := p) cal ad M e a
  have b := (M.cell.bch (Sp.map r)).isCart_bc (Sp.map E.val)
  have ev := seat E
  -- Cf. SpreadDescent.CombinerProof
  refine ⟨E,h,_,_,_,Q,_,i,s,p,
    HodgeCompanions.panel q b ev ((l.b E.zero).map (b.pullBEquiv _ _ ev))
      (fun x => ((l.b E.zero).map_apply (b.pullBEquiv _ _ ev) x).symm), ?_⟩
  exact g _ (b.comp' a _ (Sp.map_comp ..).symm) _

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GradedPolarizationLaws
