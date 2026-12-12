module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIDescent
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CITorelliSpec
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
public import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong

/-!
# Branches of the period map for complete intersections

Over a small ball in parameter space, consider the total space of the
family, whose cohomology identifies with that of each fiber by
stiffness. Transporting a marking from one fiber to all the others
gives a branch of the period map. Infinitesimal variation can be
tested along lines.

We deduce:

* finiteness on fibers (modulo projective equivalence), with control
  of the matching between markings;
* projective automorphisms act faithfully on middle Betti cohomology.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Function Filter Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI
open Cell Betti

variable {P : Format}

local notation "cpt" => Sp.pt (RingHom.id ℂ)

/-- A compact contractible-type window in parameter space with ambient family. -/
structure ArchWindow (P : Format) where
  F : Family P ℂ
  cont : Continuous F.pt
  U : Set (Eqns P ℂ)
  compact : IsCompact U
  collapses : ∀ x : U, Collapses x
  good {x} : x ∈ U → x.Good

namespace ArchWindow
variable (W : ArchWindow P)

instance : CompactSpace W.U := isCompact_iff_compactSpace.mp W.compact

def probe : C(W.U, W.F.U.X.pt ℂ) :=
  ⟨fun x => W.F.pt ⟨x.val,W.good x.prop⟩,
    W.cont.comp (continuous_subtype_val.subtype_mk _)⟩

abbrev Total := (SFT.anProbe W.probe).obj W.F.X

variable {x y : Eqns P ℂ} (hx : x ∈ W.U) (hy : y ∈ W.U)

abbrev cart := W.F.cart (.id _) (W.good hx)

lemma pt : (W.F.point (.id _) (W.good hx)).pt cpt = W.probe ⟨x,hx⟩ := by
  ext
  change (cpt).hom ≫ _ = _
  rw [Sp.hom_pt, Sp.map_id, Category.id_comp]; rfl

def here : C(W.F.X.pt (W.probe ⟨x,hx⟩), W.Total) :=
  ((SpaceOver.ev W.probe ⟨x,hx⟩ rfl).app ((SFT.anOver _).obj W.F.X)).hom

def inclusion : C(x.an (.id _), W.Total) :=
  (W.here hx).comp ((W.cart hx).an (W.pt hx))

def sample (R : Type) [CommRing R] (i : ℤ) :
    (single W.F.X).probeB W.probe R i →ₗ[R] x.fiberCell.HB cpt R i :=
  (Along.singleCart (W.cart hx)).pullB R i (W.pt hx) ∘ₗ
    (single W.F.X).evB R i W.probe ⟨x,hx⟩ rfl

lemma single_sample (R : Type) [CommRing R] (i : ℤ) (v) :
    singleB cpt R i x.scheme (W.sample hx R i v) =
      pullH R (W.inclusion hx) i (singleS (SFT.anProbe W.probe) R i W.F.X v) := by
  rw [sample, LinearMap.comp_apply, Along.singleB_pullB_cart, inclusion]
  rw [pullH_comp_apply]
  exact congrArg (pullH R ((W.cart hx).an (W.pt hx)) i)
    (singleS_natS _ R ((SFT.anOver _).whiskerLeft (SpaceOver.ev W.probe ⟨x,hx⟩ rfl)) v)

open PSpace Scheme.pt

def projection : W.F.X.X ⟶ (rel P.J (Sp ℂ)).X :=
  W.F.ι.hom ≫ (relCart P.J W.F.U.π).hom

lemma projection_over : W.projection ≫ (rel P.J (Sp ℂ)).π =
    W.F.X.π ≫ W.F.U.π := by simp [projection]

lemma cart_projection : (W.cart hx).hom ≫ W.projection = x.ι.hom := by
  rw [projection, ← Category.assoc, ← W.F.comm, Category.assoc,
    ← SFT.Cart.comp_hom, ← relCart_comp, W.F.point_section]
  simp

lemma probe_over (x : W.U) : W.F.U.π.pt (W.probe x) = cpt := by
  rw [← W.pt x.prop, ← pt_comp, W.F.point_section, pt_id]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def ambient : C(W.Total, (rel P.J (Sp ℂ)).pt cpt) := by
  refine ⟨fun x => ⟨W.projection.pt x.val.1, by
    have h : W.F.X.π.pt x.val.1 = W.probe x.val.2 := x.prop
    rw [← pt_comp, projection_over, pt_comp, h, probe_over]⟩, ?_⟩
  exact (W.projection.continuous_pt.comp
    continuous_subtype_val.fst).subtype_mk _

lemma ambient_inclusion :
    W.ambient.comp (W.inclusion hx) = x.ι.an cpt := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change W.projection.pt ((W.cart hx).hom.pt z.val) = x.ι.hom.pt z.val
  rw [← pt_comp, W.cart_projection]

variable [StiffGeometry]

lemma sample_bijective (R : Type) [CommRing R] (i : ℤ) :
    Bijective (W.sample hx R i) :=
  ((Along.isCart_singleCart (W.cart hx)).bijective_pullB R i (W.pt hx)).comp
    ((stiff_of_smooth (single W.F.X) W.probe (fun _ => W.F.proper)
      (fun _ => W.F.smooth)).bijective R i (.id _) _ (W.collapses ⟨x,hx⟩) rfl)

def onto : CupIso W.Total (x.an (.id _)) :=
  .pull (W.inclusion hx) fun R _ i =>
    by
      rw [← Bijective.of_comp_iff _
        (singleS (SFT.anProbe W.probe) R i W.F.X).bijective,
        Function.comp_def,
        ← show (singleB cpt R i x.scheme) ∘ W.sample hx R i = _ from
          funext (W.single_sample hx R i)]
      exact (singleB cpt R i x.scheme).bijective.comp (W.sample_bijective hx R i)

def between : CupIso (x.an (.id _)) (y.an (.id _)) :=
  (W.onto hx).symm.trans (W.onto hy)

lemma between_onto (R : Type) [CommRing R] (i : ℤ) (z) :
    (W.between hx hy).map R i ((W.onto hx).map R i z) =
      (W.onto hy).map R i z := by
  rw [between, CupIso.trans_apply, CupIso.symm_map, LinearEquiv.symm_apply_apply]

lemma between_sample (R : Type) [CommRing R] (i : ℤ) (v) :
    (W.between hx hy).cellMap R i (W.sample hx R i v) = W.sample hy R i v := by
  apply (singleB cpt R i y.scheme).injective
  rw [CupIso.cellMap_apply, single_sample, single_sample]
  exact W.between_onto hx hy R i _

lemma move_between [Geo.Comparison] (A : ArchInput) :
    Move A 1 (W.between hx hy) := by
  apply Move.one
  rw [ArchInput.hyper, ArchInput.hyper, ← W.ambient_inclusion hx,
    ← W.ambient_inclusion hy, pullH_comp_apply, pullH_comp_apply]
  exact W.between_onto hx hy _ _ _

end ArchWindow

variable [Geo.Comparison] {A : ArchInput} {n : Type} [DecidableEq n] [Fintype n]
  {b : Matrix n n ℚ} {x y : Eqns P ℂ}

/-- Markings from common cohomology classes over the window. -/
structure Branch (A : ArchInput) (b : Matrix n n ℚ) (W : ArchWindow P) where
  mark (x : Eqns P ℂ) : x ∈ W.U → Mark A (.id _) b x
  basis : (n → ℂ) →ₗ[ℂ] (single W.F.X).probeB W.probe ℂ P.m
  match_basis (x : Eqns P ℂ) (hx : x ∈ W.U) (v) :
    W.sample hx ℂ P.m (basis v) = (mark x hx).r.B v

variable {W : ArchWindow P}

lemma exists_branch [StiffGeometry] (hx : x ∈ W.U) (i : Mark A (.id _) b x) :
    Nonempty (Branch A b W) := by
  let S := LinearEquiv.ofBijective _ (W.sample_bijective hx ℂ P.m)
  refine ⟨⟨fun _ hy =>
      (W.move_between hx hy A).transport i (W.good hy) (one_smul _ _),
    S.symm.toLinearMap ∘ₗ i.r.B, fun y hy v => ?_⟩⟩
  rw [← W.between_sample hx, LinearMap.comp_apply,
    show W.sample hx ℂ P.m (S.symm.toLinearMap _) = _ from S.apply_symm_apply _,
    Frames.B_apply, Frames.B_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [map_smul, Frames.bc, Frames.bc, Move.transport_b, Module.Basis.map_apply, CupIso.cast]

omit [Geo.Comparison] in
lemma exists_window [FamilySpec] (hx : x.Good) :
    ∃ W : ArchWindow P, W.U ∈ 𝓝 x := by
  obtain ⟨F,c⟩ := FamilySpec.arch P
  obtain ⟨r,pos,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((FamilySpec.isOpen P).mem_nhds hx)
  exact ⟨⟨F,c,Metric.closedBall x r,isCompact_closedBall ..,
    Collapses.convex (convex_closedBall ..), fun hmem => h hmem⟩,
    Metric.closedBall_mem_nhds x pos⟩

lemma mark_nearby [StiffGeometry] (hx : x ∈ W.U) (hy : y ∈ W.U) :
    Nonempty (Mark A (.id _) b x) → Nonempty (Mark A (.id _) b y) := by
  rintro ⟨i⟩
  obtain ⟨m⟩ := exists_branch hx i
  exact ⟨m.mark y hy⟩

lemma Mark.global [FamilySpec] [StiffGeometry] (i : Mark A (.id _) b x)
    (hy : y.Good) : Nonempty (Mark A (.id _) b y) := by
  have := (isPreconnected_iff_preconnectedSpace).mp (FamilySpec.isPreconnected P)
  have loc : IsLocallyConstant (fun z : {f : Eqns P ℂ | f.Good} =>
      Nonempty (Mark A (.id _) b z.val)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z => ?_
    obtain ⟨W,h⟩ := exists_window z.prop
    have hz := mem_of_mem_nhds h
    filter_upwards [continuous_subtype_val.continuousAt (x := z) h] with w hw
    exact propext ⟨mark_nearby hw hz, mark_nearby hz hw⟩
  exact (loc.apply_eq_of_preconnectedSpace ⟨x,i.good⟩ ⟨y,hy⟩).mp ⟨i⟩

/-! ## Restrict to parameter lines and apply variation -/

open VHS IVHS

structure Disk (Q : Param) where
  T : Set ℂ
  nb : T ∈ 𝓝 (0 : ℂ)
  good : ∀ z ∈ T, Q.Good z
  compact : IsCompact T
  collapses : Collapses (⟨0,mem_of_mem_nhds nb⟩ : T)

variable {Q : Param}

instance (D : Disk Q) : CompactSpace D.T := isCompact_iff_compactSpace.mp D.compact

omit [Geo.Comparison] in
lemma Disk.zero_mem (D : Disk Q) : 0 ∈ D.T := mem_of_mem_nhds D.nb

structure Fits (D : Disk Q) (W : ArchWindow P) (x d : Eqns P ℂ) : Prop where
  good : (x.line d Q).Good
  mem : ∀ z ∈ D.T, x + z • d ∈ W.U

variable {d e : Eqns P ℂ} {D : Disk Q}

omit [Geo.Comparison] in
lemma exists_fits (nb : W.U ∈ 𝓝 x) (hd : (x.line d Q).Good) (he : (x.line e Q).Good) :
    ∃ D : Disk Q, Fits D W x d ∧ Fits D W x e := by
  have h (v : Eqns P ℂ) : ∀ᶠ z in 𝓝 (0 : ℂ), x + z • v ∈ W.U :=
    (show ContinuousAt (fun z : ℂ => x + z • v) 0 by fun_prop) (by simpa)
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Q.eventually_good.and ((h d).and (h e)))

  exact ⟨⟨_, Metric.closedBall_mem_nhds _ pos, fun _ hy => (sub hy).1, isCompact_closedBall ..,
    Collapses.convex (convex_closedBall ..) _⟩,
    ⟨hd,fun _ hy => (sub hy).2.1⟩, he,fun _ hy => (sub hy).2.2⟩

namespace Fits

omit [Geo.Comparison]

variable (hd : Fits D W x d)

def path : C(D.T, W.U) :=
  ⟨fun z => ⟨_,hd.mem z.val z.prop⟩, by fun_prop⟩

abbrev base := W.F.point (algebraMap ℂ Q.R) hd.good

abbrev cart := W.F.cart (algebraMap ℂ Q.R) hd.good

variable {z : ℂ} (hz : z ∈ D.T)

lemma pt :
    Sp.map (Q.ev z (D.good z hz)) ≫ hd.base =
      W.F.point (.id _) (W.good (hd.mem z hz)) :=
  W.F.point_map _ (RingHom.ext (Q.ev_const _ (D.good _ hz))) (x.line_eval d Q z (D.good _ hz)) _ _

lemma base_pt (z : D.T) :
    hd.base.pt (Q.probe D.T D.good z) = (W.probe.comp hd.path) z := by
  ext
  change (Sp.pt _).hom ≫ _ = _
  rw [Sp.hom_pt, hd.pt z.prop]
  rfl

lemma cell_comp :
    (Along.singleCart ((x.line d Q).cart _ (x.line_eval d Q z (D.good z hz)))).comp'
      (Along.singleCart hd.cart) _ (hd.pt hz) =
      Along.singleCart (W.cart (hd.mem z hz)) := by
  have hp : (Q.ev z (D.good z hz)).comp (algebraMap ℂ Q.R) = .id _ :=
    RingHom.ext (Q.ev_const _ (D.good _ hz))
  simp only [Along.singleCart, Along.single_comp']
  have e := W.F.cart_map _ hp (x.line_eval d Q z (D.good _ hz)) hd.good (W.good (hd.mem z hz))
  congr 1

end Fits

namespace Branch

variable (M : Branch A b W)

open scoped Classical in
def flag (x : Eqns P ℂ) : Fil (n → ℂ) :=
  if h : x ∈ W.U then (M.mark x h).flag else fun _ => ⊥

lemma flag_of_mem (hx : x ∈ W.U) : M.flag x = (M.mark x hx).flag :=
  dite_eq_left hx

variable (hd : Fits D W x d)

def line :
    (n → ℂ) →ₗ[ℂ] (single (x.line d Q).scheme).probeB (Q.probe D.T D.good) ℂ P.m :=
  (Along.singleCart hd.cart).probePull ℂ _ hd.base_pt ∘ₗ
    (single W.F.X).resB ℂ _ (W.probe.comp hd.path) W.probe hd.path (fun _ => rfl) ∘ₗ M.basis

variable {z : ℂ} (hz : z ∈ D.T)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma eval_line
    (e : (x.line d Q).map (Q.ev z (D.good z hz)) = y) (hy : y ∈ W.U) (v) :
    evalFiber D.good hz ((x.line d Q).cart _ e) (M.line hd v) = (M.mark y hy).r.B v := by
  have ey : y = x + z • d := e.symm.trans (x.line_eval ..)
  subst ey
  rw [evalFiber_apply, line, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [Along.evB_probePull _ _ _ hd.base_pt ⟨z,hz⟩
    (Q.probe_apply D.T D.good _) rfl (hd.base_pt ⟨z,hz⟩), evB_resB,
    ← Along.pullB_comp' _ _ _ _ _ (hd.pt hz), hd.cell_comp hz]
  exact M.match_basis _ hy v

lemma marked
    (e : (x.line d Q).map (Q.ev z (D.good z hz)) = y) (hy : y ∈ W.U) :
    IVHS.Marked A.fil D.good (M.line hd) (M.flag y) hz ((x.line d Q).cart _ e) where
  bijective := (show
      evalFiber D.good hz _ ∘ₗ M.line hd = (M.mark y hy).r.B
    from LinearMap.ext (M.eval_line hd hz e hy)).symm ▸ (M.mark y hy).r.bijective_B
  flag p v := by
    have := (W.good hy).smooth
    rw [M.flag_of_mem hy, M.eval_line hd hz e hy]
    exact A.mem (M.mark y hy).r p v

section

variable (hm : 0 < P.m) (hr : 0 < P.r) (hp : ¬ P.Exceptional)
include hm hr hp

lemma test [LineDetector] (hx : x ∈ W.U) (hd : Fits D W x d) :
    Horizontal (fun t : ℂ => M.flag (x + t • d)) 0 ∧
    (1 ∈ invisible (fun t : ℂ => M.flag (x + t • d)) 0 → d ∈ x.W) := by
  obtain ⟨hor, det⟩ := A.variation.test hd.good.smooth inferInstance D.nb D.good (M.line hd)
    (fun z => M.flag (x + z • d)) ((x.line d Q).cart _ (x.line_zero d Q))
    (by rw [zero_smul, add_zero]; exact M.marked hd _ _ hx)
    (Eventually.of_forall (fun z hz => ⟨_,_,
      M.marked hd hz (x.line_eval d Q z (D.good _ hz)) (hd.mem z hz)⟩))
  exact ⟨hor, fun h => (x.mem_W).mpr
    (LineDetector.tangent hm hr hp (W.good hx) hd.good (det h))⟩

lemma test_all [FamilySpec] [LineDetector] (nb : W.U ∈ 𝓝 x)
    (r : Coordinates.Regular P.m (cx b)) :
    LineTest r.model M.flag x ∧ InvisibleLe M.flag x x.W := by
  have hx := mem_of_mem_nhds nb
  have h (d : Eqns P ℂ) : Horizontal (fun t : ℂ => M.flag (x + t • d)) 0 ∧
      (1 ∈ invisible (fun t : ℂ => M.flag (x + t • d)) 0 → d ∈ x.W) := by
    obtain ⟨Q,hg⟩ := FamilySpec.line (W.good hx) d
    obtain ⟨_,hd,-⟩ := exists_fits nb hg hg
    exact M.test hm hr hp hx hd
  exact ⟨⟨by rw [M.flag_of_mem hx]; exact (M.mark x hx).hodge.flag r,
    fun d => (h d).1⟩, fun d => (h d).2⟩

end
end Branch

lemma Mark.regular (i : Mark A (.id _) b x) :
    Coordinates.Regular P.m (cx b) :=
  i.hodge.regular (by positivity)

section

variable [StiffGeometry] [FamilySpec] [OrbitSpec] [LineDetector]
  (hm : 0 < P.m) (hr : 0 < P.r) (hp : ¬ P.Exceptional) (p : ProjectiveRanks)
include hm hr hp p

lemma Mark.family (i : Mark A (.id _) b x) :
    MarkedFamily {y : Eqns P ℂ | y.Good} Eqns.ProjEquiv Eqns.W
      i.regular (Mark A (.id _) b) Mark.flag Mark.Rel where
  open_ := FamilySpec.paramOpen P
  equiv := ⟨fun _ => .refl _, Eqns.ProjEquiv.symm, Eqns.ProjEquiv.trans⟩
  motions := OrbitSpec.motions P
  positive _ j := j.hodge.flag i.regular
  match_ _ _ e := Mark.match_of_equiv p e
  branch y hy := by
    obtain ⟨W,nb⟩ := exists_window hy
    obtain ⟨M⟩ := exists_branch (mem_of_mem_nhds nb) (i.global hy).some
    refine ⟨M.flag,(M.test_all hm hr hp nb i.regular).2,?_⟩
    filter_upwards [eventually_eventually_nhds.mpr nb] with z hz
    have h := mem_of_mem_nhds hz
    exact ⟨(M.test_all hm hr hp hz i.regular).1, W.good h, _, (M.flag_of_mem h).symm⟩

/-- Finiteness mechanism over ℂ: in a sequence where each flag is
matched to a common flag, there is a projective equivalence matching two
of the markings, realizing *the prescribed match* in cohomology. -/
lemma marked_repetition (sl : Slice.{0})
    {f : ℕ → Eqns P ℂ} (i : ∀ j, Mark A (.id _) b (f j))
    (G : Fil (n → ℂ)) (g : ℕ → GL n ℤ) (hg : ∀ j, Carries (cx b) (g j) (i j).flag G) :
    ∃ j k, j < k ∧ Mark.Rel (i j) (i k) ((g j)⁻¹ * g k) :=
  ((i 0).family hm hr hp p).duplicate sl f (fun j => (i j).good) i G g hg
    (fun r r' => r.trans r'.symm)

end

/-! ## Detecting projective automorphisms

If there is a nonscalar automorphism acting trivially, we can find two
lines with a lift of it to a projective equivalence, in directions that
are infinitesimally distinct in the quotient by motions. Along the two
lines, our local branch must have the same values: over a small disk,
we've identified the Betti markings by restriction from both total spaces;
the equivalence matches them at the center, hence over the disk
(by stiffness). By the analytic slice lemma and infinitesimal variation
this is impossible.
-/

lemma Mark.flag_eq (i : Mark A (.id _) b x) (j : Mark A (.id _) b y)
    (f : x.fiberCell ⟶ y.fiberCell)
    (h : ∀ v, pullB cpt ℂ P.m f (j.r.B v) = i.r.B v) :
    i.flag = j.flag := by
  have e : pullMat (.id _) f j.r.b i.r.b = 1 :=
    (Frames.expresses_pull _ _ _).unique
      ((Expresses.one _).congr_left fun k => by
        rw [← i.r.B_single, ← j.r.B_single, h])
      i.r.formsBasis_bc.linearIndependent
  have hom := A.natural.pull .top f j.r i.r
  have c : Carries (cx b) 1 j.flag i.flag :=
    carries_of_isHom (by rw [map_one, Units.val_one, ← e]; exact hom) (by simp) id
  ext p v
  simpa only [map_one, Units.val_one, one_mulVec] using c.fil p v

namespace Disk

variable {X Y : SchFT Q.R} {X' Y' : SchFT ℂ} {z : ℂ} (hz : z ∈ D.T)

omit [Geo.Comparison] in
lemma eval_pull {cx : SFT.Cart (Sp.map (Q.ev z (D.good _ hz))) X' X}
    {cy : SFT.Cart (Sp.map (Q.ev z (D.good _ hz))) Y' Y}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : cx.Comm cy g f) (m : ℤ) (v) :
    evalFiber D.good hz cx (pullS _ ℂ m (singleMap f) v) =
      pullB cpt ℂ m (singleMap g) (evalFiber D.good hz cy v) := by
  rw [evalFiber_apply, evalFiber_apply, (Along.comm_singleCart h).pullB ℂ m, ← pullS_evB]

omit [Geo.Comparison] in
lemma eval_center [StiffGeometry] (hs : Smooth X.π) (hp : IsProper X.π)
    (cx : SFT.Cart (Sp.map (Q.ev 0 Q.good_zero)) X' X) (m : ℤ) :
    Bijective (evalFiber (n := m) D.good D.zero_mem cx) :=
  ((Along.isCart_singleCart cx).bijective_pullB ..).comp
    ((stiff_of_smooth (single X) (Q.probe D.T D.good) (fun _ => hp) (fun _ => hs)).bijective
      _ _ (.id _) _ D.collapses rfl)

end Disk

namespace Branch

variable [StiffGeometry] {g : GL P.J ℂ} (M : Branch A b W)
  (hd : Fits D W x d) (he : Fits D W x e)
  (h : x.Lift x g)
  (htriv : pullB cpt ℂ P.m h.cell = LinearMap.id)
  (lift : (x.line d Q).Lift (x.line e Q) (GeneralLinearGroup.map (algebraMap ℂ Q.R) g))

include hd he h htriv lift

lemma line_pull (hx : x ∈ W.U) (v) :
    pullS _ ℂ P.m (singleMap lift.iso.hom) (M.line he v) = M.line hd v := by
  have comm := lift.map_comm (Q.ev 0 Q.good_zero)
    (x.line_zero d Q) (x.line_zero e Q)
    (by ext; exact Q.ev_const 0 Q.good_zero _) h
  apply (Disk.eval_center (D := D) hd.good.smooth inferInstance
    ((x.line d Q).cart _ (x.line_zero d Q)) P.m).injective
  unfold Eqns.Lift.cell at htriv
  rw [Disk.eval_pull D.zero_mem comm, htriv, LinearMap.id_apply,
    M.eval_line he _ _ hx,
      M.eval_line hd _ _ hx]

lemma flags (hx : x ∈ W.U) (z) (hz : z ∈ D.T) :
    M.flag (x + z • d) = M.flag (x + z • e) := by
  have d' := x.line_eval d Q z (D.good z hz)
  have e' := x.line_eval e Q z (D.good z hz)
  have hg := lift.map_eq _ d' e' rfl
  have comm := lift.map_comm _ d' e' rfl hg
  rw [M.flag_of_mem (hd.mem z hz), M.flag_of_mem (he.mem z hz)]
  exact Mark.flag_eq _ _ (singleMap hg.iso.hom) (fun v => by
    rw [← M.eval_line he hz e',
      ← Disk.eval_pull hz comm, M.line_pull hd he h htriv lift hx,
      M.eval_line hd hz _ (hd.mem z hz)])

end Branch

lemma detects [StiffGeometry] [FamilySpec] [OrbitSpec] [LieRigidity] [LineDetector]
    (sl : Slice.{0}) (A : ArchInput)
    (hm : 0 < P.m) (hr : 0 < P.r) (hp : ¬ P.Exceptional)
    (hx : x.Good) : Detects x := by
  intro g h triv
  by_contra ne
  obtain ⟨d,e,Q,nmem,gd,ge,lift⟩ :=
    OrbitSpec.aut hm hr hp hx (LieRigidity.lieScalar hm hr hp hx) h ne
  obtain ⟨W,nb⟩ := exists_window hx
  have hx' := mem_of_mem_nhds nb
  obtain ⟨n,b,⟨i⟩⟩ := Mark.exists_mark A (.id _) hx
  obtain ⟨M⟩ := exists_branch hx' i
  obtain ⟨D,hd,he⟩ := exists_fits nb gd ge
  exact nmem (sl.line_sub i.regular.model M.flag x x.W
    ((eventually_eventually_nhds.mpr nb).mono
      (fun _ hy => (M.test_all hm hr hp hy i.regular).1))
    (M.test_all hm hr hp nb i.regular).2 d e
    (mem_of_superset D.nb fun z hz => M.flags hd he h triv lift hx' z hz))

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
