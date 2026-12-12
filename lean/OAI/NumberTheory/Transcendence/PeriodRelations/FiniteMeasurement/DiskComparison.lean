module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.EtaleClasses
import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.CuspSections
import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Neighborhoods
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong
import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
import OAI.NumberTheory.Transcendence.Deep.CDGASh.Hcell
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Geo.An.QLine
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex

public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.GaloisAction
import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Solutions

/-!
# Cusp comparison on a sufficiently small disk; completion of Radar

Spread the étale marker to an étale neighborhood and compare with
the shining Betti class. Code adapts `MumfordTate.M.Mark.ScalarArch`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
open Premeasurement Betti Filter Topology Polynomial

attribute [local irreducible] CxSh.god CxSh.Arrow.rg Cell.Along.pullHet

namespace Hot
open MumfordTate.M Beacon

variable [AnRegular] [EtaleAnFacts]
variable {k : Type} [Field k] (v : k →+* ℂ)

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

variable {F : Family ι k[X]} {b : Beacon F r}
variable {f : k[X] →+* R} (a : SFT.CartNat (Sp.map f) G F) (h : f X = 0)
    (e : (Sp.map f).pt s = (point v 0))

omit [AnRegular] [LinearOrder ι] [Fintype ι] in
lemma EB_center_sq :
    (centralMap a h).comp ((Arch.relSites s).pre G) =
      (fromAn v F).comp (topSites.preMap (a.an e)) := by
  refine Sites.Map.ext (funext fun i => TopSite.geom_ext fun x => Subtype.ext ?_)
  exact congrArg (fun p : Sp ℂ => (a.app i).hom (x.val.hom p)) (Subsingleton.elim _ _)

lemma EB_cellCenter {x : (Cube.cell F).HB (point v 0) A r} (hx : Premeasurement.Spark v b x) :
    (Cube.cell G).EB s A r (b.cellCenter a h A) = (Cube.along a).pullB A r e x := by
  apply EB_cube
  erw [cellCenter, AddEquiv.apply_symm_apply, etCenter, Sites.Map.restrict_contra,
    EB_center_sq v s a h e, ← Sites.Map.restrict_contra, Cube.along, Cell.Along.mapS_pullB_cartAlong]
  exact (Spark.zig v hx).nat (a.an e)

end Hot

namespace Inlay
open OAI.NumberTheory.Transcendence.Analytic LaurentSeries
open MumfordTate.M.Stage (XX powerIn)
open scoped PowerSeries

variable {k : Type} [Field k] {n r : ℕ}
variable (S : Scene n r k) (s : k →+* ℂ)

structure Branch (m : ℕ) where
  B : Type
  [ring : CommRing B]
  j : k[X] →+* B
  et : Etale (Sp.map j)
  clear : IsUnit (algebraMap B (Localization.Away (j X)) (j S.d))
  g : ℂ → B →+* ℂ
  hol : HolAt (fun z => Sp.pt (g z)) 0
  near : ∀ᶠ z in 𝓝 (0 : ℂ), (g z).comp j = eval₂RingHom s z
  a : H S.F r m j
  mark : move (g 0) near.self_of_nhds a = center S.beacon (eval₂_X ..) m

attribute [instance] Branch.ring

lemma exists_g {B : Type} [CommRing B] (j : k[X] →+* B) (hj : Etale (Sp.map j))
    (v : B →+* ℂ) (hv : v.comp j = zeroPt s) :
    ∃ g : ℂ → B →+* ℂ, HolAt (fun z => Sp.pt (g z)) 0 ∧ g 0 = v ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (g z).comp j = eval₂RingHom s z := by
  obtain ⟨f,hf,h₀,h⟩ := ((Sp.map j).smoothAt (Sp.pt v).support).exists_ptSection
    (x := Sp.pt v)
  have e : (Sp.map j).pt (Sp.pt v) = point s 0 := by rw [Sp.map_pt, Sp.toRingHom_pt,hv]
  rw [e] at hf h₀ h
  refine ⟨fun z => (f (point s z)).toRingHom, ?_, by simp [h₀], ?_⟩
  · simpa [Function.comp_def] using hf.comp (holAt_point s _)
  filter_upwards [(continuous_point s).continuousAt.eventually h] with z hz
  rw [id_eq, Function.comp_apply, Sp.map_pt] at hz
  exact Sp.ptEquiv.symm.injective hz

lemma exists_branch [EtCellPBC.{0}] (m : ℕ) [NeZero m] :
    Nonempty (Branch S s m) := by
  let Q := S.d.divX
  let A := Localization.Away Q
  let i := algebraMap k[X] A
  have hc : IsUnit (zeroPt s Q) := by
    rw [zeroPt, coe_eval₂RingHom, eval₂_at_zero, show Q.coeff 0 = 1 from
      (coeff_divX ..).trans S.coeff_one, map_one]
    exact isUnit_one
  let ℓ : A →+* ℂ := IsLocalization.Away.lift Q hc
  have el : ℓ.comp i = zeroPt s := DFunLike.ext _ _ (IsLocalization.Away.lift_eq Q hc)
  obtain ⟨B,_,b,hb,v,c,a,ha⟩ :=
    EtCellPBC.spread (Cube.isCart_along (bridge S.F ℓ el))
      (proper_thing S.projective i) (R := ZMod m) isOfFinAddOrder_of_finite
      (center S.beacon (eval₂_X ..) m)
  obtain ⟨b,rfl⟩ : ∃ b', Sp.map b' = b := ⟨_,Sp.map_pre b⟩
  obtain ⟨v,rfl⟩ : ∃ v', Sp.map v' = v := ⟨_,Sp.map_pre v⟩
  have ev : v.comp b = ℓ := by
    rw [← Sp.map_comp] at c
    exact (Sp.pre_map _).symm.trans ((congrArg Sp.pre c).trans (Sp.pre_map _))
  let j := b.comp i
  have hv : v.comp j = zeroPt s := by rw [← el, ← ev]; rfl
  let p := Cube.along (bridge S.F b (f := i) rfl)
  let q := Cube.along (bridge S.F v hv)
  have z : q.comp' p _ c = Cube.along (bridge S.F ℓ el) := by
    apply (Cube.isCart_along (toFam S.F i)).hom_ext
    simp [p,q,j,bridge_base]
  obtain ⟨x,hx⟩ := EtCellPBC.on_chart c p (k := q) (by rw [← z]; simp) a ha
  have et : Etale (Sp.map j) := by
    have : IsOpenImmersion (Sp.map i) := IsOpenImmersion.of_isLocalization Q
    rw [show Sp.map j = _ from Sp.map_comp b i]
    infer_instance
  obtain ⟨g,hg,rfl,e⟩ := exists_g s j et v hv
  refine ⟨⟨B, j,et, ?_, g, hg,e,x,hx⟩⟩
  have qj : IsUnit (j Q) := (IsLocalization.Away.algebraMap_isUnit Q (S := A)).map b
  rw [show S.d = X * Q by simpa [Q,S.coeff_zero] using S.d.X_mul_divX_add.symm, map_mul, map_mul]
  exact (IsLocalization.Away.algebraMap_isUnit _).mul (qj.map _)

variable {S s} {m : ℕ} (b : Branch S s m)

lemma Branch.analytic (x : b.B) : AnalyticAt ℂ (fun z => b.g z x) 0 :=
  ((Sp.regAt_pt_iff.mp b.hol).apply x).analyticAt

def Branch.expansion : b.B →+* ℂ⟦X⟧ where
  toFun x := taylorSeries 0 (fun z => b.g z x)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; exact taylorSeries_add (b.analytic x) (b.analytic y)
  map_mul' x y := by simp only [map_mul]; exact taylorSeries_mul (b.analytic x) (b.analytic y)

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

lemma Branch.ex_comp : b.expansion.comp b.j = disk s := by
  apply Polynomial.ringHom_ext
  · intro x
    have eg : (fun z => b.g z (b.j (C x))) =ᶠ[𝓝 0] (fun _ => s x) := by
      filter_upwards [b.near] with z hz
      rw [← RingHom.comp_apply, hz]
      simp
    exact (taylorSeries_congr eg).trans (by simp [disk])
  · have eg : (fun z => b.g z (b.j X)) =ᶠ[𝓝 0] id := by
      filter_upwards [b.near] with z hz
      rw [← RingHom.comp_apply, hz]
      simp
    exact (taylorSeries_congr eg).trans (by simp [disk])

variable [EtCellPBC.{0}] [NeZero m]

lemma Branch.ex_mark : move b.expansion b.ex_comp b.a = core S s m := by
  apply core_unique
  rw [move_twice]
  exact (move_congr b.ex_zero _).trans b.mark

variable {M : Type} [CommRing M] [Algebra S.line.R M] (I : Inlay S M m)

lemma Branch.sum [CharZero k] (y) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
      ∀ (e : (b.g z).comp b.j = eval₂RingHom s z) (hz : IsUnit (eval₂RingHom s z S.d)),
        HasSumAt (mapHom s (I.postcard y)) z (I.val hz (move (b.g z) e b.a) y) := by
  obtain ⟨x,l,hx⟩ := I.clear b.a (b.j X) b.clear y
  have he : mapHom s (I.postcard y) * XX ℂ ^ l = powerIn ℂ (b.expansion x) := by
    have u : ((powerIn ℂ).comp b.expansion) (b.j X) = XX ℂ := by
      rw [RingHom.comp_apply, ← RingHom.comp_apply b.expansion, b.ex_comp, disk_X,
        MumfordTate.M.Stage.powerIn_X]
    erw [postcard_agree, mail, halo, ← b.ex_mark, move_twice, ← u]
    exact hx _ (by rw [u]; exact isUnit_single_one _) _ _
  filter_upwards [b.ex_sum x] with z sum nz e hz
  have u : b.g z (b.j X) = z := by rw [← RingHom.comp_apply,e]; simp
  apply sum_cancel (k := l) nz
  rw [he, ← show b.g z (b.j X) ^ l = z ^ l by rw [u],
    hx _ (by rw [u]; exact nz.isUnit)]
  exact sum

variable (S s) in
def Match (z : ℂ) (a : H S.F r m (eval₂RingHom s z)) (v : S.B s z (ZMod m)) : Prop :=
  (cell S.F _).EB stdC _ r a =
    (Cube.along (toFam S.F _)).pullB _ r (Cell.pt_idC (point s z)) v

variable [ZigComparison]

omit [EtCellPBC] [NeZero m] in
lemma Branch.total {U : Set ℂ} (e : ∀ z : U, (b.g z).comp b.j = eval₂RingHom s z)
    (hc : Continuous (fun z : U => Sp.pt (b.g z))) :
    ∃ w : S.Over s U (ZMod m), ∀ z : U,
      Match S s z (move (b.g z) (e z) b.a) (S.eval s (ZMod m) z.prop w) := by
  let f : C(U, (Sp b.B).pt ℂ) := ⟨_,hc⟩
  have h (z : U) : (Sp.map b.j).pt (f z) = probe s U z := by
    rw [Sp.map_pt, show f z = Sp.pt (b.g z) from rfl, Sp.toRingHom_pt, e]
    rfl
  have : Etale (Sp.map b.j) := b.et
  have : IsSFT (Sp.map b.j) := by constructor
  let π := Sp.map (algebraMap k k[X])
  have : IsSFT π := (SFT.aff k k[X]).sft
  obtain ⟨w,hw⟩ := Cell.exists_probe_EB (Sp.map b.j ≫ π) f (Sp.pt s)
    (fun z => by
      change π.pt ((Sp.map b.j).pt (f z)) = _
      rw [h,probe_apply,Premeasurement.point]
      rw [show π = _ from rfl, Sp.map_pt, Sp.toRingHom_pt]
      congr 1
      ext; simp [Polynomial.algebraMap_eq]) b.a
  obtain ⟨v,rfl⟩ := ((Cube.isCart_along (toFam S.F b.j)).bijective_probePull _ _ h).2 w
  refine ⟨v, fun z => ?_⟩
  have ew := hw z
  rw [Cell.Along.evB_probePull _ _ _ _ _ _ rfl (h z)] at ew
  have sq : Sp.map (b.g z) ≫ Sp.map b.j = Sp.map (eval₂RingHom s z) := by
    rw [← Sp.map_comp,e]
  have sq' : (Cube.along (bridge S.F (b.g z) (e z))).comp' (Cube.along (toFam S.F b.j))
      _ sq = Cube.along (toFam S.F _) :=
    Cell.Along.base_injective (by rw [Cell.Along.comp'_base, bridge_base])
  have p : (Sp.map (b.g z)).pt stdC = f z := Cell.pt_idC (f z)
  rw [Match, move, Cell.Along.EB_pullHet _ _ _ p, ← ew, ← sq']
  exact (Cell.Along.pullB_comp' _ _ p (h z) _ _ _ _ _).symm

variable [AnRegular] [EtaleAnFacts] [CharZero k]

lemma sum_near {V : Set ℂ} (hV : V ∈ 𝓝 0) (h0 : 0 ∈ V)
    (v : S.Over s V (ZMod m)) (hv : Shines s S.beacon h0 v) (y : M) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (hz : z ∈ V), z ≠ 0 →
    ∀ (h : IsUnit (eval₂RingHom s z S.d)),
      ∃ a, Match S s z a (S.eval s _ hz v) ∧
        HasSumAt (mapHom s (I.postcard y)) z (I.val h a y) := by
  obtain ⟨b⟩ := exists_branch S s m
  let U : Set ℂ := {z | (b.g z).comp b.j = eval₂RingHom s z ∧
    ContinuousAt (fun w => Sp.pt (b.g w)) z}
  have hu : U ∈ 𝓝 (0 : ℂ) :=
    b.near.and (b.hol.eventually.mono fun _ h => h.continuousAt)
  have hc : Continuous (fun z : U => Sp.pt (b.g z)) :=
    continuous_iff_continuousAt.mpr fun z => z.prop.2.comp continuous_subtype_val.continuousAt
  obtain ⟨w,hw⟩ := b.total (fun z : U => z.prop.1) hc
  have q0 := mem_of_mem_nhds hu
  have em : Match S s 0 (center S.beacon (eval₂_X ..) m) (S.eval s _ q0 w) := by
    rw [← b.mark]
    exact hw ⟨0,q0⟩
  have ev : Match S s 0 (center S.beacon (eval₂_X ..) m) (S.eval s _ h0 v) :=
    Hot.EB_cellCenter s _ _ _ _ hv
  have eq : S.eval s _ q0 w = S.eval s _ h0 v :=
    ((Cube.isCart_along (toFam S.F _)).bijective_pullB ..).injective
      (Eq.trans (Eq.symm em) ev)
  have hp (i) : IsProper (S.cell.X i).π :=
    have : IsProjective (S.cell.X i).π := S.projective i
    IsProjective.isProper _
  filter_upwards [b.sum I y, Margin.nearby s S.cell r _ hp hu hV q0 h0 w v eq] with z hs he hz nz h
  obtain ⟨hzu,_,ew⟩ := he
  change S.eval s _ hzu w = S.eval s _ hz v at ew
  rw [←ew]
  exact ⟨_, hw ⟨z,hzu⟩, hs nz _ h⟩

end Inlay

/-! ## The canonical cohomology cover -/

namespace Plate

open Cell Inlay

variable {k : Type} [Field k] {n r : ℕ}
variable (S : Scene n r k)

section
variable {A B : Type} [CommRing A] [CommRing B]
variable {f : k[X] →+* A} {g : k[X] →+* B}

lemma nest_eq (hf : IsUnit (f S.d)) :
    Sp.map (ordin S hf) ≫ gate S = Sp.map f := by
  rw [gate, ← Sp.map_comp, ordin_comp]

def nest (hf : IsUnit (f S.d)) : Along (cell S.F f) (OrdCell S) (Sp.map (ordin S hf)) :=
  (cart_back S).lift (Cube.along (toFam S.F f)) _ (nest_eq S hf)

lemma cart_nest (hf : IsUnit (f S.d)) :
    (nest S hf).IsCart :=
  (cart_back S).isCart_lift (Cube.isCart_along _) _ _

lemma nest_bridge (hf : IsUnit (f S.d)) (hg : IsUnit (g S.d))
    (φ : A →+* B) (e : φ.comp f = g) :
    (Cube.along (bridge S.F φ e)).base ≫ (nest S hf).base = (nest S hg).base := by
  rw [← Along.comp'_base _ _ _ (by rw [← Sp.map_comp, comp_ordin S φ e hf hg])]
  refine congrArg Along.base ((cart_back S).hom_ext ?_)
  simp [nest,bridge_base]

end

variable (s : k →+* ℂ)

lemma coord_ordin (z : S.plane s) (h : IsUnit (eval₂RingHom s z S.d)) :
    ordin S h = coord S s z := by
  apply IsLocalization.ringHom_ext (Submonoid.powers S.d)
  rw [ordin_comp, coord_poly]

lemma nest_leg (z : S.plane s) (h : IsUnit (eval₂RingHom s z S.d)) :
    Sp.map (RingHom.id ℂ) ≫ Sp.map (ordin S h) = (foot S s z).hom := by
  rw [Sp.map_id, Category.id_comp, coord_ordin]; rfl

variable {S} [EtCellPBC.{0}] {m : ℕ}
variable {M : Type} [CommRing M] [Algebra S.line.R M] [Algebra.Etale S.line.R M]
variable {h : (OrdCell S).EtReady (ZMod m) r}
variable (w : h.Plate M)

def inlay : Inlay S M m where
  val hf := w.sectionSol (cart_nest S hf)
  natural hf hg φ e a y :=
    w.sectionSol_pull _ _ φ (comp_ordin S φ e hf hg)
      _ (nest_bridge S hf hg φ e) a y

variable [ZigComparison]

lemma toLeg_nest (z : S.plane s) (hz : IsUnit (eval₂RingHom s z S.d))
    (a : H S.F r m (eval₂RingHom s z)) (v)
    (ha : Match S s z a v) :
    ∃ a' : (here S s z).Het (ZMod m) r,
      (here S s z).EB stdC _ r a' = toLeg S s z _ v ∧
      ∀ y, (inlay w).val hz a y = w.sol (Leg S s z) a' y := by
  let u := (cart_nest S hz).lift (Leg S s z).arrow _ (nest_leg S s z hz)
  refine ⟨u.pullHet _ _ a, ?_, fun y => ?_⟩
  · have pt : (Sp.map (ordin S hz)).pt stdC = pano S s z := by
      rw [coord_ordin]; exact Cell.pt_idC _
    have e : (cell S.F _).EB stdC _ r a = (nest S hz).pullB _ _ pt (toOrd S s z _ v) := by
      have z' : (nest S hz).comp' (back S) _ (nest_eq S hz) =
          Cube.along (toFam S.F _) := Along.IsCart.lift_comp' ..
      unfold Match at ha
      exact ha.trans (by rw [← z']; exact Along.pullB_comp' _ _ pt (gate_pt ..) ..)
    rw [Along.EB_pullHet u _ _ (Cell.pt_idC stdC), e]
    exact Eq.trans
      (Along.pullB_comp' _ _ (Cell.pt_idC stdC) pt _ (nest_leg S s z hz) _ _ _).symm
      (congrArg (fun arr => Along.pullB arr (ZMod m) r (Cell.pt_idC (pano S s z))
        (toOrd S s z _ v))
        ((cart_nest S hz).lift_comp' (Leg S s z).arrow _ (nest_leg S s z hz)))
  · refine Eq.trans ?_ (w.sectionSol_geo (coord S s z) (Leg S s z) _ y)
    exact (w.sectionSol_pull (cart_nest S hz) (τ := coord S s z) (Leg S s z).cart (RingHom.id ℂ)
      (by rw [RingHom.id_comp,coord_ordin]) u (Along.IsCart.lift_base ..) a y).symm

variable [CharZero k] [NeZero m] [AnRegular] [EtaleAnFacts] [MumfordTate.M.CenterExcision]

open LaurentSeries

public theorem letter :
    ∃ letter : Sol (algebraMap S.line.R k⸨X⸩) M,
      (∀ y, Guarded S (letter y)) ∧
      ∀ (s : k →+* ℂ)
        (V : Set ℂ) (_ : V ∈ 𝓝 0) (h0 : 0 ∈ V)
        (v : S.Over s V (ZMod m)) (_ : Shines s S.beacon h0 v) (y : M),
        ∃ δ : ℝ, 0 < δ ∧
        ∀ z : S.plane s, ‖(z : ℂ)‖ < δ → ∀ hz : (z : ℂ) ∈ V,
          ∃ a : (here S s z).Het (ZMod m) r,
            (here S s z).EB stdC _ r a = toLeg S s z _ (S.eval s _ hz v) ∧
            HasSumAt (mapHom s (letter y)) z (w.sol (Leg S s z) a y) := by
  refine ⟨(inlay w).postcard, (inlay w).guard, ?_⟩
  intro s V hV h0 v hv y
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp ((inlay w).sum_near hV h0 v hv y)
  refine ⟨δ,hδ,?_⟩
  intro z hz hzv
  obtain ⟨a,ha,hs⟩ := h (by simpa using hz) hzv (S.not_zero z) (S.on_plane z).isUnit
  obtain ⟨a',eb,e⟩ := toLeg_nest s w z (S.on_plane z).isUnit a _ ha
  exact ⟨a', eb, by rw [← e]; exact hs⟩

end Plate
end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement

end

/-!
# Assembling radar

Finish the last ingredient, the tone: analytically continue the readers
from the near-disk construction (`Plate.letter`); transfer from the plate
to a general labeled cover using finite-monodromy equivariance.
-/

noncomputable section
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement

open Premeasurement Betti Curves Cell Site EtSite LaurentSeries
open scoped LaurentSeries

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx Along.pullHet

section

variable [ArtinKit] [EtCellPBC.{0}] [StiffGeometry]
variable {k : Type} [Field k] {n r : ℕ}
variable {S : Scene n r k}
variable {m : ℕ} [NeZero m]
variable {h : (OrdCell S).EtReady (ZMod m) r}
variable {M : Type} [CommRing M] [Algebra S.line.R M] [Algebra.Etale S.line.R M]
variable (w : h.Plate M)

section

variable {s : k →+* ℂ}

omit [EtCellPBC] [StiffGeometry] in
def receive (z : S.plane s) : S.B s z (ZMod m) ≃ (here S s z).Het (ZMod m) r :=
  (toLeg S s z _).toEquiv.trans
    (Equiv.ofBijective _ (ArtinKit.EB (here S s z) stdC m r)).symm

omit [EtCellPBC] [StiffGeometry] in
lemma receive_EB (z : S.plane s) (a : S.B s z (ZMod m)) :
    (here S s z).EB stdC _ r (receive z a) = toLeg S s z _ a :=
  (Equiv.ofBijective _ (ArtinKit.EB (here S s z) stdC m r)).apply_symm_apply _

def received (z : S.plane s) (a : S.B s z (ZMod m)) :
    TrackPt M (pano S s z) :=
  w.sol (Leg S s z) (receive z a)

lemma received_follows [Module.Finite S.line.R M] {d}
    (e : Echo S s d (ZMod m)) :
    Follows (f := pano S s) (fun z => received w z (e.val z)) d where
  tr {x y p} hp := by
    unfold received
    rw [w.trSol _ (Leg S s y)]
    apply congrArg
    apply (ArtinKit.EB (here S s y) stdC m r).1
    rw [receive_EB, ← e.tr hp]
    exact eb_walk _ _ _ _ h _ _ _ (receive_EB ..)

end

variable [Module.Finite S.line.R M]

lemma broadcast [CharZero k] [OAI.NumberTheory.Transcendence.Betti.AnRegular] [MumfordTate.M.CenterExcision] :
    ∃ L : Sol (algebraMap S.line.R k⸨X⸩) M, (∀ y, Guarded S (L y)) ∧
      ∀ (s : k →+* ℂ) (d : ℝ) (_ : Band (S.plane s) d) (z : S.plane s)
        (v) (_ : Brought S s d z v) (y : M),
        HasSumAt (mapHom s (L y)) z (received w z (S.coeff s z ℤ (ZMod m) v) y) := by
  obtain ⟨L,hL,h⟩ := Plate.letter w
  refine ⟨L,hL, ?_⟩
  intro s d b z v hv y
  obtain ⟨e,⟨ε,hε,h0,u,hu,he⟩,he'⟩ := brought_echo (ZMod m) b hv
  obtain ⟨δ,hδ,h'⟩ := h s _ (Metric.closedBall_mem_nhds _ hε) h0 u hu y
  rw [← he']
  refine (received_follows w e).series b (hol_pano S s) y (lt_min hε hδ)
    ?_ z hv.small
  intro x hx hx'
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx
  obtain ⟨a,ha,hs⟩ := h' x hx₂ (mem_closedBall_zero_iff.mpr hx₁.le)
  have ea : a = receive x (e.val x) := by
    apply (ArtinKit.EB (here S s x) stdC m r).1
    rw [ha, receive_EB, ← he x _ hx']
  rw [ea] at hs
  exact hs

variable [CharZero k] [SmoothGeneric]
variable {P : Shape}
variable {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
variable {ι : R →+* S.line.R}
variable {A : Type} [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]

variable (b : Labels A ι (sweep S P) m)

def relaySol (x : Port S P) (s : Sol x.geo.rv M) : Sol (x.over ι).rv A :=
  b.val x (x.pal.label ((w.sol x.leg).symm s))

omit [Module.Finite S.line.R M] in
lemma relaySol_eq (x : Port S P) (a) :
    relaySol w b x (w.sol x.leg a) = b.val x (x.pal.label a) := by
  unfold relaySol
  erw [Equiv.symm_apply_apply]

lemma relaySol_tr {x y : Port S P} (p : Scan x y) (s) :
    ((spMap ι).sendPath p).trSol (relaySol w b x s) =
      relaySol w b y (p.trSol s) := by
  obtain ⟨a,rfl⟩ := (w.sol x.leg).surjective s
  erw [w.trSol x.leg y.leg p a, relaySol_eq, relaySol_eq]
  exact (b.compat p _).trans (congrArg (b.val y) (label_wave x.pal y.pal a p).symm)

variable [Nonempty (Port S P)]

lemma transfer :
    ∃ φ : Sol ((algebraMap S.line.R M).comp ι) A,
      ∀ (x : Port S P) (s : Sol x.geo.rv M) (a : A), s (φ a) = relaySol w b x s a := by
  let := ι.toAlgebra
  let := ((algebraMap S.line.R M).comp ι).toAlgebra
  have : IsScalarTower R S.line.R M := .of_algebraMap_eq (fun _ => rfl)
  let x₀ := Classical.ofNonempty (α := Port S P)
  obtain ⟨u,hu⟩ := full_pull (x := x₀.geo) (relaySol w b x₀) (relaySol_tr w b)
  let φ : Sol ((algebraMap S.line.R M).comp ι) A := ⟨u.toRingHom, u.commutes⟩
  refine ⟨φ,fun x s a => ?_⟩
  obtain ⟨p⟩ := path_nonempty x₀.geo x.geo
  obtain ⟨s₀,rfl⟩ := p.trSol.surjective s
  have hu₀ : res φ x₀.geo s₀ = relaySol w b x₀ s₀ := DFunLike.ext _ _ (hu s₀)
  rw [← relaySol_tr w b p, ← hu₀, p.trSol_res]
  rfl

variable [AnRegular] [MumfordTate.M.CenterExcision]

include w in
lemma tone_plate : ∃ series, Tone ι b series := by
  obtain ⟨φ,hφ⟩ := transfer w b
  obtain ⟨L,hL,h⟩ := broadcast w
  let u : Sol ((algebraMap S.line.R k⸨X⸩).comp ι) A :=
    ⟨L.toRingHom.comp φ.toRingHom, fun a =>
      (congrArg L (φ.commutes a)).trans (L.commutes _)⟩
  refine ⟨u, fun f => hL (φ f), ?_⟩
  intro x δ hδ v hv f
  let a := receive x.z (S.coeff x.s x.z ℤ (ZMod m) v)
  have e : x.pal.label a = fun j => (x.seat.coords v j : ZMod m) := by
    refine (x.pal_label v a ?_).trans ?_
    · exact (receive_EB ..).trans (coeff_toLeg ..).symm
    · ext j; simp
  have g : w.sol x.leg a (φ f) = b.val x (fun j => (x.seat.coords v j : ZMod m)) f :=
    (hφ x _ f).trans (by rw [relaySol_eq,e])
  rw [← g]
  exact (hasSumAt_mapHom ..).mp (h x.s δ (band_of_poles _ _ _ hδ) x.z v hv (φ f))

lemma tone : ∃ series, Tone ι b series := by
  let x := Classical.ofNonempty (α := Port S P)
  have h := (ord_ready S x.s x.z).ready m
  obtain ⟨_,_,_,_,_,⟨w⟩⟩ := h.plate
  exact tone_plate w b

end

public theorem Radars.of_hypotheses
    [ArtinKit] [EtCellPBC.{0}] [SmoothGeneric]
    [AnRegular] [MumfordTate.M.CenterExcision] [Geo.Comparison] [MumfordTate.EmptyNatural] :
    Radars where
  exists_radar S P := ⟨{
    toSweep := sweep S P
    twined := @(fun x y _ hx hy σ hσ p => x.sweep_twined y hx hy p σ hσ)
    arith := @(fun x hs _ hx σ hσ p => x.sweep_arith hx p hs σ hσ)
    extend := sweep_extend
    tone := by intros; exact tone _ }⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
