module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkEtZero
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkSpark
public import OAI.NumberTheory.Transcendence.Deep.Artin.BET
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong
import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkProximity
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkScalarLocal
import OAI.NumberTheory.Transcendence.MumfordTate.M.Ray
import OAI.NumberTheory.Transcendence.Deep.Lisse.CellArch
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
import OAI.NumberTheory.Transcendence.Deep.CDGASh.Hcell
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Geo.An.QLine
import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex

/-!
# Archimedean scalar reading

First compare the spark with the étale marker in the zero fiber.
Spread the latter over an étale neighborhood of zero. On an
analytic branch, it therefore gives a lump of Betti classes,
meaning one total class reading the fiberwise classes obtained
by EB comparison. By topological proper base change, this
agrees with the beam nearby.

Scalar functions of these étale classes read as meromorphic
functions of the parameter, via the branch. Laurent expansions
agree with formal scalar readings: the marker on the étale
neighborhood specializes at zero correctly, hence via formal
branch gives the prescribed formal class; clearing allows
computation of the scalar.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Betti Filter Topology Polynomial

attribute [local irreducible] CxSh.god CxSh.Arrow.rg

variable [AnRegular] [EtaleAnFacts]

namespace Beacon

variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {R : Type} [CommRing R] {r : ℕ}
variable {G : Family ι R}
variable (s : (Sp R).pt ℂ) {A : Type} [CommRing A]

lemma EB_cube (x : (Cube.cell G).Het A r) (y)
    (h : Cell.Zig ((Cube.baseCell ι).mapS G (SFT.anFunctor s) A r y)
      (((Arch.relSites s).pre G).restrict (Cube.baseCell ι) A r (etOnCube G r A x))) :
    (Cube.cell G).EB s A r x = y := by
  rw [Cell.EB_apply']
  apply (((Cube.cell G).zigs _ A r (fun Y => Y.bettiRegular s)).shBet_eq _ _).mpr
  apply (Cell.zig_map_iff G (SFT.anFunctor s) y _).mpr
  unfold Cube.cell
  erw [Sites.Map.hpre_restrict]
  exact h

variable {F : Family ι ℚ[X]} {b : Beacon F r}
variable {f : ℚ[X] →+* R} (a : SFT.CartNat (Sp.map f) G F) (h : f X = 0)
    (e : (Sp.map f).pt s = qCenter)

omit [AnRegular] [LinearOrder ι] [Fintype ι] in
lemma EB_center_sq :
    (centralMap a h).comp ((Arch.relSites s).pre G) =
      (fromAn F).comp (topSites.preMap (a.an e)) := by
  refine Sites.Map.ext (funext fun i => TopSite.geom_ext fun x => Subtype.ext ?_)
  exact congrArg (fun p : Sp ℂ => (a.app i).hom (x.val.hom p)) (Subsingleton.elim _ _)

lemma EB_cellCenter {x : (Cube.cell F).HB qCenter A r} (hx : b.Spark x) :
    (Cube.cell G).EB s A r (b.cellCenter a h A) = (Cube.along a).pullB A r e x := by
  apply EB_cube
  erw [cellCenter, AddEquiv.apply_symm_apply, etCenter, Sites.Map.restrict_contra,
    EB_center_sq s a h e, ← Sites.Map.restrict_contra, Cube.along, Cell.Along.mapS_pullB_cartAlong]
  exact hx.zig.nat (a.an e)

end Beacon

namespace Stage

attribute [local irreducible] Cell.Along.pullHet

local notation "idC" => RingHom.id ℂ

open OAI.NumberTheory.Transcendence.Analytic

variable (S : Stage) {n : ℕ}

abbrev etRead (z : ℂ) (u : S.eGroup z n) := (S.atPt z).EB (Sp.pt idC) (ZMod n) S.r u

abbrev lens (z : ℂ) := (S.ptChart (S.at_aff z)).pullB (ZMod n) S.r (Sp.qLine_map idC z)

omit [AnRegular] [EtaleAnFacts] in
lemma lens_injective (z : ℂ) : Function.Injective (S.lens (n := n) z) :=
  ((S.isCart_ptChart _).bijective_pullB _ _ _).1

lemma etRead_zero {v : S.BeamSpace (ZMod n)} (h : S.Beam v) :
    S.etRead 0 (S.etZero ℂ n) = S.ray idC 0 S.zero_region v :=
  Beacon.EB_cellCenter _ _ _ _ h

/-- A simultaneous branch at zero. -/
structure Branch (n : ℕ) where
  B : Type
  [ring : CommRing B]
  [alg : Algebra ℚ B]
  [finiteType : Algebra.FiniteType ℚ B]
  t : B
  punctured : S.On (algebraMap B (Localization.Away t) t)
  g : ℂ → B →+* ℂ
  hol : HolAt (fun z => Sp.pt (g z)) 0
  near : ∀ᶠ z in 𝓝 0, g z t = z
  u : S.eGroup t n
  mark : S.etMove (g 0) near.self_of_nhds u = S.etZero ℂ n

attribute [instance] Branch.ring Branch.alg Branch.finiteType

omit [AnRegular] [EtaleAnFacts] in
lemma exists_g {B : Type} [CommRing B] (j : ℚ[X] →+* B) (hj : j.Etale)
    (s : B →+* ℂ) (hs : s (j X) = 0) :
    ∃ g : ℂ → B →+* ℂ, HolAt (fun z => Sp.pt (g z)) 0 ∧ g 0 = s ∧ ∀ᶠ z in 𝓝 0, g z (j X) = z := by
  have : Etale (Sp.map j) := HasRingHomProperty.Spec_iff.mpr hj
  obtain ⟨f,hf,h₀,h⟩ := ((Sp.map j).smoothAt (Sp.pt s).support).exists_ptSection
    (x := Sp.pt s)
  have e : (Sp.map j).pt (Sp.pt s) = Sp.qLine 0 := by
    apply Sp.qLine.symm.injective
    simpa [Sp.qLine_symm_apply]
  rw [e] at hf h₀ h
  refine ⟨fun z => (f (Sp.qLine z)).toRingHom, ?_, by simp [h₀], ?_⟩
  · simpa [Function.comp_def] using hf.comp (Sp.regAt_qLine _)
  filter_upwards [Sp.qLine.continuous.continuousAt.eventually h] with z hz
  have := congrArg Sp.qLine.symm hz
  rw [id_eq, Sp.qLine.symm_apply_apply] at this
  simpa [Sp.qLine_symm_apply] using this

omit [AnRegular] [EtaleAnFacts] in
lemma branch [EtCellPBC.{0}] (n : ℕ) [NeZero n] : Nonempty (S.Branch n) := by
  obtain ⟨P,hp,hd⟩ := S.anchor.shape
  let Q := P.map (algebraMap ℤ ℚ)
  let A := Localization.Away Q
  let i := algebraMap ℚ[X] A
  let c := eval₂RingHom (algebraMap ℚ ℂ) 0
  have hc : IsUnit (c Q) := by
    simp only [c,Q, coe_eval₂RingHom, ← eval_map, ← coeff_zero_eq_eval_zero, coeff_map, hp,
      map_one]
    exact isUnit_one
  let l : A →+* ℂ := IsLocalization.Away.lift Q hc
  have hl : l (i X) = 0 := (IsLocalization.Away.lift_eq Q hc X).trans (eval₂_X ..)
  obtain ⟨B,_,_,j,s,e,hj,-,u,hu⟩ := S.spread_et (i X) 0 l hl n S.r (S.etZero ℂ n)
  have et : (j.comp i).Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.etale_algebraMap.mpr inferInstance) hj
  have : Algebra.FiniteType ℚ B := by
    rw [←RingHom.finiteType_algebraMap,
      Subsingleton.elim (algebraMap ℚ B) ((j.comp i).comp (algebraMap ℚ ℚ[X]))]
    have ft : (j.comp i).FiniteType := by
      let := (j.comp i).toAlgebra
      have : Algebra.Etale ℚ[X] B := et
      exact inferInstanceAs (Algebra.FiniteType ℚ[X] B)
    exact ft.comp (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨g,hg,rfl,d⟩ := exists_g _ et s e
  refine ⟨{ B := B, t := j (i X), punctured := ?_, g := g, hol := hg, near := d, u := u, mark := hu }⟩
  let D := Localization.Away (j (i X))
  let k := algebraMap B D
  rw [On, hd, eval₂_mul, eval₂_X]
  refine (IsLocalization.Away.algebraMap_isUnit (j (i X)) (S := D)).mul ?_
  have e' : (k.comp j).comp i = eval₂RingHom (algebraMap ℚ D) (k (j (i X))) := by
    apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim ..
    · simp
  change IsUnit (eval₂RingHom (algebraMap ℚ D) (k (j (i X))) Q)
  rw [← e']
  exact (IsLocalization.Away.algebraMap_isUnit Q (S := A)).map (k.comp j)

variable {S} (b : S.Branch n)

omit [AnRegular] [EtaleAnFacts] in
lemma Branch.total [ZigComparison]
    {U : Set ℂ} (hg : ∀ z : U, b.g z b.t = z)
    (hc : Continuous (fun z : U => Sp.pt (b.g z))) :
    ∃ w, ∀ z : U,
      S.lens (n := n) z (QProbe.evalB _ S.r _ z.prop w) =
        S.etRead z (S.etMove _ (hg z) b.u) := by
  let gf := algebraMap ℚ b.B
  have : IsSFT (Sp.map gf) := (SFT.aff ℚ b.B).sft
  let f : C(U, (Sp b.B).pt ℂ) := ⟨_,hc⟩
  obtain ⟨w,hw⟩ := Cell.exists_probe_EB (Sp.map gf) f (Sp.pt (algebraMap ℚ ℂ))
    (fun _ => Subsingleton.elim ..) b.u
  have h (z : U) : (Sp.map (eval₂RingHom (algebraMap ℚ b.B) b.t)).pt (f z) = qProbe U z :=
    (Sp.qLine_map ..).trans (congrArg Sp.qLine (hg z))
  obtain ⟨v,rfl⟩ := ((S.isCart_ptChart (S.at_aff b.t)).bijective_probePull _ _ h).2 w
  refine ⟨v, fun z => ?_⟩
  have ew := hw z
  rw [Cell.Along.evB_probePull _ _ _ _ _ _ rfl (h z)] at ew
  have e : (Sp.map (b.g z)).pt (Sp.pt idC) = f z := Cell.pt_idC (f z)
  rw [etRead, etMove, Cell.Along.EB_pullHet _ _ _ e, ← ew,
    lens, ← S.change_chart _ (hg z) (S.at_aff b.t) (S.at_aff _)]
  exact Cell.Along.pullB_comp' _ _ e (h z) _ _ _ _ _

lemma Branch.shine [ZigComparison] {v : S.BeamSpace (ZMod n)} (hv : S.Beam v) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∃ (e : b.g z b.t = z) (hz : z ∈ S.region),
      S.etRead z (S.etMove _ e b.u) = S.ray idC z hz v := by
  let U : Set ℂ := {z | b.g z b.t = z ∧ ContinuousAt (fun w => Sp.pt (b.g w)) z}
  have hu : U ∈ 𝓝 (0 : ℂ) :=
    b.near.and (b.hol.eventually.mono fun _ h => h.continuousAt)
  have hc : Continuous (fun z : U => Sp.pt (b.g z)) :=
    continuous_iff_continuousAt.mpr fun z => z.prop.2.comp continuous_subtype_val.continuousAt
  obtain ⟨w, hw⟩ := b.total (fun z : U => z.prop.1) hc
  have hr : S.region ∈ 𝓝 (0 : ℂ) :=
    Metric.closedBall_mem_nhds _ (mul_pos (by norm_num) S.base.pos_real)
  have hp i : IsProper ((S.atChart S.C.aff).X i).π := by
    have := S.projective_atChart S.C.aff i
    exact IsProjective.isProper _
  let z : U := ⟨0, mem_of_mem_nhds hu⟩
  have e := hw z
  change S.lens (n := n) 0 _ = S.etRead 0 (S.etMove (b.g 0) _ _) at e
  rw [b.mark, S.etRead_zero hv] at e
  filter_upwards [QProbe.nearby (S.atChart S.C.aff) S.r (ZMod n) hp hu hr
    (show 0 ∈ U from z.prop) S.zero_region w v (S.lens_injective 0 e)]
    with x h
  obtain ⟨hx,hx',g⟩ := h
  exact ⟨hx.1,hx', (hw ⟨x,hx⟩).symm.trans (congrArg (S.lens x) g)⟩

open LaurentSeries
open scoped PowerSeries

section
omit [AnRegular] [EtaleAnFacts]

lemma Branch.analytic (x : b.B) : AnalyticAt ℂ (fun z => b.g z x) 0 :=
  ((Sp.regAt_pt_iff.mp b.hol).apply x).analyticAt

def Branch.expansion : b.B →+* ℂ⟦X⟧ where
  toFun x := taylorSeries 0 (fun z => b.g z x)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; exact taylorSeries_add (b.analytic x) (b.analytic y)
  map_mul' x y := by simp only [map_mul]; exact taylorSeries_mul (b.analytic x) (b.analytic y)

lemma Branch.ex_t : b.expansion b.t = PowerSeries.X := by
  exact (taylorSeries_congr (g := id) b.near).trans (by simp)

lemma Branch.ex_zero : PowerSeries.constantCoeff.comp b.expansion = b.g 0 :=
  RingHom.ext fun _ => constantCoeff_taylorSeries ..

lemma Branch.ex_sum (x : b.B) :
    ∀ᶠ z in 𝓝 0, HasSumAt (powerIn ℂ (b.expansion x)) z (b.g z x) := by
  filter_upwards [eventually_hasSum_taylorSeries (b.analytic x)] with z h
  exact (hasSumAt_coe _).mpr (by rw [sub_zero] at h; exact h)

lemma sum_cancel {z : ℂ} (hz : z ≠ 0) {x : ℂ} {s : ℂ⸨X⸩} {k : ℕ}
    (h : HasSumAt (s * XX ℂ ^ k) z (x * z ^ k)) : HasSumAt s z x := by
  let w : ℂ⸨X⸩ := HahnSeries.single (-1) 1
  have e : XX ℂ * w = 1 := by simp [w, XX, HahnSeries.single_mul_single]
  have hw : HasSumAt w z z⁻¹ := by simpa using HasSumAt.single (z := z) (-1) 1
  have := h.mul (hw.pow hz k) hz
  rwa [mul_assoc s, mul_assoc x, ← mul_pow, ← mul_pow, e, mul_inv_cancel₀ hz,
    one_pow, one_pow, mul_one, mul_one] at this

variable [EtCellPBC.{0}] [NeZero n]

lemma Branch.ex_mark :
    S.etMove b.expansion b.ex_t b.u = S.etDisk ℂ n := by
  apply S.eq_etDisk
  rw [etMove_twice]
  exact (S.etMove_same b.ex_zero _).trans b.mark

lemma Branch.sum {f : S.EtScalar n} {s : ℚ⸨X⸩} (h : FormalScalar f s) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (e : b.g z b.t = z) (hz : S.On z),
      HasSumAt (laurier ℂ s) z (f.val _ hz (S.etMove _ e b.u)) := by
  obtain ⟨k,x,hx⟩ := f.clear b.u b.punctured
  have he : laurier ℂ s * XX ℂ ^ k = powerIn ℂ (b.expansion x) := by
    rw [h.agree, etLaurent, ← b.ex_mark, etMove_twice]
    exact hx _ _ _ _
  filter_upwards [b.ex_sum x] with z hz e hi
  apply sum_cancel (k := k) hi.isUnit.ne_zero
  rwa [he, hx]

end

variable [EtCellPBC.{0}] [ZigComparison]

lemma FormalScalar.arch [NeZero n] {f : S.EtScalar n} {s : ℚ⸨X⸩}
    (h : FormalScalar f s) : ScalarArch f s := by
  rintro _ _ ⟨v,hv,rfl⟩
  obtain ⟨b⟩ := S.branch n
  obtain ⟨δ,hδ,k⟩ := Metric.eventually_nhds_iff.mp
    ((b.shine (Beacon.Shines.post hv (Int.castRingHom (ZMod n)))).and (b.sum h))
  refine ⟨δ,hδ,fun z hz γ hγ => ?_⟩
  obtain ⟨⟨e,hz',hey⟩,hs⟩ := k (y := (z:ℂ)) (by rwa [dist_zero_right])
  refine ⟨S.etMove (x := b.t) (b.g z) e b.u, ?_,
    (hasSumAt_mapHom (algebraMap ℚ ℂ) s).mp (hs e (S.on_complex z))⟩
  rw [S.walk_ray γ hγ, ← etRead, hey, ray_eq, ray_eq]
  erw [Cell.Along.postS_pullB]
  exact congrArg (S.lens (n := n) z) ((S.atChart S.C.aff).postS_evB ℤ S.r (qProbe S.region)
    (Int.castAddHom (ZMod n)) _ (s := Sp.qLine z) (show qProbe S.region ⟨z, hz'⟩ = _ from rfl) v).symm

public theorem EtScalarMarker.assemblyStep [CenterExcision] : EtScalarMarker := by
  constructor
  intro S p h n _
  refine ⟨S.standardSeed n, fun f => ?_⟩
  obtain ⟨s,hs⟩ := exists_formalScalar f
  exact ⟨s, hs.reading h hs.arch⟩

end Stage
end OAI.NumberTheory.Transcendence.MumfordTate.M
