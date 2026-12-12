module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Kodaira
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Frame
public import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Transcendence.Geo.An.Proper
public import OAI.NumberTheory.Transcendence.Geo.QC.GAGA
public import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
public import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
public import OAI.NumberTheory.Transcendence.Geo.An.StalkSmooth
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Analytic sections

Connect the Kodaira input to actual sections of analytic line bundles,
then construct projective maps. Gives GAGA for line bundles
(`Algebraization`).

The key point for existence is global generation of a high ample
twist (analytic Kodaira input); then we just algebraize the map to
projective space by Chow and pull back O(1).

Also descent of global generation by coherent GAGA.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open CategoryTheory Limits AlgebraicGeometry
open Analytic Analytic.Kahler Kodaira
open Filter Topology

variable {ι : Type}
section analytic
variable {X : Type} [TopologicalSpace X] [Plots X]

/-- Values of a raw section of any analytic line bundle. -/
def vals : (HolSheaf X).Raw →+* (X → ℂ) where
  toFun s x := HolRing.value (s x)
  map_one' := funext fun _ => map_one _
  map_zero' := funext fun _ => map_zero _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  map_add' _ _ := funext fun _ => map_add _ _ _

variable {L H : HolLine X} {x : X} {s t : (HolSheaf X).Raw} {u : (HolSheaf X).Rawˣ}

theorem vals_inv (u : (HolSheaf X).Rawˣ) :
    vals ↑(u⁻¹) = (vals u.val)⁻¹ := by
  change (Units.map vals.toMonoidHom (u⁻¹)).val = _
  rw [map_inv, Units.val_inv_eq_inv_val]
  rfl

theorem vals_zpow (u : (HolSheaf X).Rawˣ) (k : ℤ) :
    vals ↑(u ^ k) = vals u.val ^ k := by
  change (Units.map vals.toMonoidHom (u ^ k)).val = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

theorem vals_isUnit : vals s x ≠ 0 ↔ IsUnit (s x) :=
  (HolRing.isUnit_iff (x := s x)).symm

theorem vals_ne (u : (HolSheaf X).Rawˣ) (x : X) : vals u.val x ≠ 0 :=
  vals_isUnit.mpr <| LineBundle.isUnit_apply ..

theorem holAt_ratio (hs : L.RegAt x s) (hu : L.RegAt x u) :
    HolAt (vals s / vals u.val) x := by
  rw [div_eq_mul_inv, ← vals_inv, ← map_mul, mul_comm]
  exact (HolSheaf.regAt_values (hu.frame_iff.mp hs)).1

def frames (L : HolLine X) : Frames X where
  frame f x := ∃ u : (HolSheaf X).Rawˣ, L.RegAt x u ∧ vals u.val = f
  cover x :=
    let ⟨u,h⟩ := L.exists_frame x
    ⟨_,u,h,rfl⟩
  ne_zero := by rintro _ _ ⟨u,_,rfl⟩; exact vals_ne u _
  persist := by
    rintro _ _ ⟨u,h,rfl⟩
    exact h.eventually.mono fun _ hy => ⟨u,hy,rfl⟩
  ratio := by
    rintro _ _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact holAt_ratio hu hv

theorem vals_section (hs : L.Reg s) : (frames L).IsSection (vals s) := by
  rintro x _ ⟨u,h,rfl⟩
  exact holAt_ratio (hs x) h

theorem unique_vals (hs : L.RegAt x s) (ht : L.RegAt x t)
    (h : vals s =ᶠ[𝓝 x] vals t) : s x = t x := by
  obtain ⟨u,hu⟩ := L.exists_frame x
  apply (LineBundle.isUnit_apply (u⁻¹) x).mul_left_cancel
  refine (HolSheaf.regAt_values (hu.frame_iff.mp hs)).2.symm.trans ?_
  refine Eq.trans (holGerm_congr ?_) (HolSheaf.regAt_values (hu.frame_iff.mp ht)).2
  change vals _ =ᶠ[𝓝 x] vals _
  rw [map_mul, map_mul]
  exact EventuallyEq.rfl.mul h

/-- Criterion for the existence of a global section with prescribed values. -/
theorem exists_vals (L : HolLine X) (f : X → ℂ)
    (h : ∀ x, ∃ s, L.RegAt x s ∧ vals s =ᶠ[𝓝 x] f) :
    ∃ s, L.Reg s ∧ vals s = f := by
  choose s hs e using h
  refine ⟨fun x => s x x, fun x => (hs x).congr ?_,
    funext fun x => (e x).self_of_nhds⟩
  filter_upwards [(hs x).eventually, eventually_eventually_nhds.mpr (e x)] with y h₁ h₂
  exact unique_vals h₁ (hs y) (EventuallyEq.trans h₂ (e y).symm)

theorem exists_vals_of_holAt (L : HolLine X) (f : X → ℂ)
    (h : ∀ x, ∃ u : (HolSheaf X).Rawˣ, L.RegAt x u ∧ HolAt (f / vals u.val) x) :
    ∃ s, L.Reg s ∧ vals s = f := by
  apply exists_vals
  intro x
  obtain ⟨u,hu,hf⟩ := h x
  refine ⟨_, hu.left_mul (HolSheaf.regAt_germ hf), ?_⟩
  rw [map_mul]
  filter_upwards [hf.eventually] with y hy
  rw [Pi.mul_apply, show vals _ y = _ from value_holGerm hy, Pi.div_apply]
  exact div_mul_cancel₀ _ (vals_ne u _)

/-- Analytic global generation. -/
def Generated (L : HolLine X) : Prop :=
  ∀ x, ∃ s, L.Reg s ∧ IsUnit (s x)

theorem generated_twist {k : ℤ} (h : GeneratedTwist (frames L) (frames H) k) :
    Generated (L * H ^ k) := by
  intro x
  obtain ⟨f,hx,hf⟩ := h x
  suffices ∃ s, (L * H ^ k).Reg s ∧ vals s = f by
    obtain ⟨s,hs,rfl⟩ := this
    exact ⟨s,hs,vals_isUnit.mp hx⟩
  apply exists_vals_of_holAt
  intro y
  obtain ⟨u,hu⟩ := L.exists_frame y
  obtain ⟨v,hv⟩ := H.exists_frame y
  refine ⟨u * v ^ k, hu.mul (hv.zpow k), ?_⟩
  rw [Units.val_mul, map_mul, vals_zpow]
  exact hf y _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩

/-- A projective-valued function is given by sections of L. -/
def BySections (L : HolLine X) (f : X → CP ι) : Prop :=
  ∃ s : ι → (HolSheaf X).Raw, (∀ i, L.Reg (s i)) ∧
    ∀ x, PSpace.Rep (f x) (fun i => vals (s i) x)

theorem Generated.projective [CompactSpace X] (h : Generated L) :
    ∃ (ι : Type) (_ : Finite ι) (f : X → CP ι), BySections L f := by
  choose s hs hu using h
  obtain ⟨I,_,cover⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {y | IsUnit (s x y)}) (fun x _ => (hs x x).eventually_isUnit (hu x))
  have unimod (x : X) : PSpace.Unimod (fun i : ↥I => vals (s i) x) := by
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ x))
    exact PSpace.unimod_iff.mpr ⟨⟨i,hi⟩, isUnit_iff_ne_zero.mpr (vals_isUnit.mpr hx)⟩
  choose f hf using fun x => (unimod x).exists_pt
  exact ⟨_, inferInstanceAs (Finite ↥I), f, _, fun i => hs i, hf⟩

variable {f : X → CP ι}

theorem BySections.holAt [Finite ι] (h : BySections L f) (x : X) :
    HolAt f x := by
  obtain ⟨s,hs,rep⟩ := h
  obtain ⟨u,hu⟩ := L.exists_frame x
  refine CP.regAt_of_rep (v := fun y => (vals u.val y)⁻¹ • fun i => vals (s i) y) ?_
    (.of_forall fun y => CP.rep_smul (rep y) (inv_ne_zero (vals_ne u y)))
  refine regAt_pi.mpr fun i => (holAt_ratio (hs i x) hu).congr (.of_forall fun y => ?_)
  rw [Pi.div_apply, div_eq_mul_inv, mul_comm]
  rfl

theorem BySections.isomorphic (h : BySections L f) (h' : BySections H f) :
    L.Isomorphic H := by
  obtain ⟨s,hs,rep⟩ := h
  obtain ⟨t,ht,rep'⟩ := h'
  choose a e using fun x => (rep x).exists_unit_smul (rep' x)
  suffices ∃ r, (H / L).Reg r ∧ vals r = fun x => (a x).val by
    obtain ⟨r,hr,eq⟩ := this
    have unit : IsUnit r := Pi.isUnit_iff.mpr fun x =>
      vals_isUnit.mp <| by rw [eq]; exact (a x).ne_zero
    exact ⟨unit.unit, LineBundle.principal_mul_eq_iff.mpr hr⟩
  apply exists_vals
  intro x
  obtain ⟨i,hx⟩ := PSpace.unimod_iff.mp (rep x).unimod
  obtain ⟨u,hu,inv⟩ := (hs i x).exists_inv (vals_isUnit.mp hx.ne_zero)
  refine ⟨_, (ht i x).mul hu, ?_⟩
  filter_upwards [inv] with y hy
  rw [map_mul, Pi.mul_apply, show vals (t i) y = (a y).val * _ from congrFun (e y).symm i,
    mul_assoc]
  change _ * (HolRing.value (s i y) * HolRing.value (u y)) = _
  rw [← map_mul, hy, map_one, mul_one]

end analytic

/-! ## Projective maps from schemes -/

section projective
variable {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ)

theorem holReg {L : X.X.Line} {t : X.X.Raw} (ht : L.Reg t) :
    (X.holLine s L).Reg ((X.π.anHolMap s).rawMap t) :=
  (X.π.anHolMap s).reg_lineMap ht

theorem vals_hol (t : X.X.Raw) (x : X.pt s) :
    vals ((X.π.anHolMap s).rawMap t) x = x.val.eval t :=
  X.π.value_anHolMap x (t x.val.support)

variable (i : X.X ⟶ PSpace ι)

theorem holLine_bySections :
    BySections (X.holLine s (i.lineMap (PSpace.O1 _))) (fun x => i.pt x.val) := by
  refine ⟨_, fun j => holReg X s ((PSpace.reg_X j).pull i), fun x => ?_⟩
  simp only [vals_hol]
  exact (PSpace.hasCoords_pull_X i).rep x.val

variable [Finite ι] [Smooth X.π] [IsClosedImmersion (prod.lift X.π i)] {ω : KForm (CP ι)}

theorem FS_properties (hω : FS ω) :
    let H := frames (X.holLine s (i.lineMap (PSpace.O1 _)))
    H.Isolates ∧ H.HasMetric (kform X s i ω).form := by
  obtain ⟨t, ht, rep⟩ := holLine_bySections X s i
  have emb := i.holEmbedding_of_prod X.π (s := s)
  exact hω _ emb.holImmersion emb.isEmbedding.injective _ _
    (fun j => vals_section (ht j)) rep

end projective

/-! ## Algebraization -/

attribute [local instance] IsProjective.isProper CManifold.metrizableSpace_of_lindelof

section complex
variable (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π] [AlgebraizeMap]

open Scheme

theorem algebraize_proj [Finite ι] (f : X.pt cxPt → CP ι) (hf : ∀ x, HolAt f x) :
    ∃ i : X.X ⟶ PSpace ι, (fun x => i.pt x.val) = f := by
  let e := anFstHomeomorph (PSpace ι) cxPt
  obtain ⟨g,w,hg⟩ := AlgebraizeMap.exists_complex (π := X.π)
    (e.symm ∘ f) (fun x => (holAt_anFstHomeomorph_symm _).comp (hf x))
  refine ⟨g ≫ prod.snd, ?_⟩
  rw [← anFstHomeomorph_comp_an _ w, hg]
  exact funext fun x => e.apply_symm_apply (f x)

theorem algebraize_generated (L : HolLine (X.pt cxPt)) (h : Generated L) :
    ∃ M, (X.holLine cxPt M).Isomorphic L := by
  obtain ⟨ι,_,f,hf⟩ := h.projective
  obtain ⟨i,rfl⟩ := algebraize_proj X f hf.holAt
  exact ⟨_, (holLine_bySections X cxPt i).isomorphic hf⟩

theorem algebraize_line (K : Kodaira.Results) (L : HolLine (X.pt cxPt)) :
    ∃ M, (X.holLine cxPt M).Isomorphic L := by
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := X.π)
  obtain ⟨ω,hω⟩ := K.reference ι
  obtain ⟨his,hm⟩ := FS_properties X cxPt i hω
  obtain ⟨n,hn⟩ := (K.high _ (frames L) _ his hm).exists
  obtain ⟨M,hM⟩ := algebraize_generated X _ (generated_twist hn)
  refine ⟨M * ((i.lineMap (PSpace.O1 _)) ^ (n : ℤ))⁻¹, ?_⟩
  rw [map_mul, map_inv, map_zpow]
  exact (mul_inv_cancel_right L _) ▸ hM.mul (.refl _)

end complex

/-! ## Descent of generation -/
section descent

variable {k : Type} [Field k] (X : SchFT k) (s : (Sp k).pt ℂ)

theorem exists_specializes (x : X.X) : ∃ y : X.pt s, x ⤳ y.val.support := by
  obtain ⟨y,hy⟩ := X.π.exists_geom_of_locallyClosed s
    (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
  exact ⟨y,specializes_iff_mem_closure.mpr hy⟩

theorem isUnit_alg (x : X.X) (y : X.pt s) (e : x ⤳ y.val.support)
    {L : X.X.Line} {t : X.X.Raw} (ht : L.Reg t)
    (h : IsUnit ((X.π.anHolMap s).rawMap t y)) : IsUnit (t x) := by
  rw [← vals_isUnit, vals_hol, y.val.eval_def, ← isUnit_iff_ne_zero, isUnit_map_iff] at h
  exact (((ht _).eventually_isUnit h).filter_mono e).self_of_nhds

variable [Smooth X.π] [IsProjective X.π] [QC.GAGA]

-- Similar to Geo/Log/ComparisonProof.
theorem comparison :
    QC.Comp X.π s.toRingHom (X.π.anHolMap s) (HolSheaf _).holScalar := by
  let ρ : RingSh.Map (TopSite.map (ContinuousMap.id _)) (X.π.ASheaf s)
      (HolSheaf (X.pt s)) :=
    ⟨_, (X.π.anHol s).good.comp (RingSh.Map.topId _).good⟩
  have h := QC.GAGA.absolute ρ IsEmbedding.id Function.surjective_id X.π.bijective_anHol
  have e : ρ.sections.comp (X.π.ASheaf s).holScalar = (HolSheaf _).holScalar := by
    refine RingHom.ext fun c => ?_
    ext x
    exact (X.π.anHolOs x).commutes c
  rw [e] at h
  exact h

theorem gen_descent {L : X.X.Line} (h : Generated (X.holLine s L)) :
    L.GloballyGenerated := by
  intro x
  obtain ⟨y,e⟩ := exists_specializes X s x
  obtain ⟨t, ht, hu⟩ := h y
  have bc := (comparison X s).sections _ L.fp ((X.π.anHolMap s).isBC_mapLine L)
  let := Module.compHom L.toMod.Sections X.π.spSections
  let := Module.compHom ((X.π.anHolMap s).lineMap L).toMod.Sections
    (HolSheaf (X.π.An s)).holScalar
  refine bc.induction
    (fun t => IsUnit (show HolSheaf _ y from t y ()) → ∃ f, L.Reg f ∧ IsUnit (f x))
    ?_ ?_ (Sheets.mkGlobal _ t (LineBundle.reg_iff_global.mp ht)) hu
  · intro c v hv
    have reg : L.Reg (fun x => v x ()) := LineBundle.reg_iff_global.mpr v.isGlobal
    exact ⟨_, reg, isUnit_alg X s x y e reg
      (isUnit_of_mul_isUnit_right (x := algebraMap ℂ _ c) hv)⟩
  · intro a b ia ib hab
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hab).elim ia ib

theorem unit_descent (hsur : Function.Surjective s.toRingHom)
    (L : X.X.Line) (u : (HolSheaf (X.pt s)).Rawˣ)
    (h : (X.holLine s L).Reg u.val) : ∃ v : X.X.Rawˣ, L.Reg v.val := by
  have bc := (comparison X s).sections _ L.fp ((X.π.anHolMap s).isBC_mapLine L)
  let := Module.compHom L.toMod.Sections X.π.spSections
  let := Module.compHom ((X.π.anHolMap s).lineMap L).toMod.Sections
    (HolSheaf (X.π.An s)).holScalar
  obtain ⟨v, hv⟩ := bc.surjective hsur
    (Sheets.mkGlobal _ u.val (LineBundle.reg_iff_global.mp h))
  have reg : L.Reg (fun x => v x ()) := LineBundle.reg_iff_global.mpr v.isGlobal
  have unit : IsUnit (show X.X.Raw from (fun x => v x ())) := by
    refine Pi.isUnit_iff.mpr fun x => ?_
    obtain ⟨y,e⟩ := exists_specializes X s x
    have eq : (X.π.anHolMap s).rawMap (fun x => v x ()) y = u.val y :=
      congrArg (fun w => w y ()) hv
    exact isUnit_alg X s x y e reg (eq.symm ▸ LineBundle.isUnit_apply u y)
  exact ⟨unit.unit, reg⟩

theorem iso_descent (hsur : Function.Surjective s.toRingHom)
    (L M : X.X.Line) (h : (X.holLine s L).Isomorphic (X.holLine s M)) :
    L.Isomorphic M := by
  obtain ⟨u,e⟩ := h
  rw [LineBundle.principal_mul_eq_iff, ← map_div] at e
  obtain ⟨v,hv⟩ := unit_descent X s hsur _ _ e
  exact ⟨v, LineBundle.principal_mul_eq_iff.mpr hv⟩

end descent

theorem Algebraization.of_hypotheses [AlgebraizeMap] [QC.GAGA] (K : Kodaira.Results) :
    Algebraization where
  exists_line X _ _ := algebraize_line X K
  reflects X _ _ {L M} := iso_descent X cxPt (by
    rw [cxPt, Sp.toRingHom_pt]
    exact fun x => ⟨x,rfl⟩) L M

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard
