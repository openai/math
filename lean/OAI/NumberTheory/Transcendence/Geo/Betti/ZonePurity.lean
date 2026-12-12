module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Purity
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneNormal
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneStd
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneSupport

/-!
# Proof of purity

Globalize the stalk calculation via flabby complexes.
Also verify the product formula, in a version retaining support.
-/

@[expose] public section
noncomputable section

open Set Function Filter Topology

namespace OAI.NumberTheory.Transcendence.Betti

open Analytic Zone StdTheta

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [Plots X] [Plots Y]
  {R : Type} [CommRing R] {i j : ℤ}
  {S : Set X} {T : Set Y} {r t : ℕ}

namespace PureSupport

variable (p : PureSupport r S)
include p

/-! ## Orientation -/

lemma flabby :
    FlabbyCx (fun x : S => relax (A := R) (le_suppAt S {x.val})) := by
  have := p.regular.metrizable
  exact flabby_supp p.closed

lemma stalk_gen (x : S) :
    Cx.SingleGen R (p.stalkIso x _ (stdTheta R r)) :=
  (Cx.SingleGen.map_iff (fun i => (p.stalkIso x i).toLinearMap)
    (fun _ => LinearEquiv.bijective _) rfl).mp (gen_stdTheta R r)

lemma stalk_low (x : S) (j : ℤ) (hj : j < 2*r) :
    Subsingleton (H R (suppAt S {x.val}) j) :=
  (p.stalk_gen x).van j hj.ne

lemma exists_boxOrientation :
    ∃ a : H R (supp S) (2*r), ∀ x : S,
      relaxH (le_suppAt S {x.val}) a = p.stalkIso x _ (stdTheta R r) := by
  refine (p.flabby).H_exists p.stalk_low (fun x => p.stalkIso x _ (stdTheta R r)) ?_
  intro x
  obtain ⟨c,hx⟩ := p.patch x.property
  obtain ⟨z,hz,e⟩ := Cx.cl_surj (c.cl p (stdTheta R r))
  obtain ⟨u,rfl⟩ := relax_surj (le_suppAt S c.U) Subset.rfl z
  refine ⟨u,?_⟩
  filter_upwards [continuous_subtype_val.continuousAt (c.op.mem_nhds hx)] with y hy
  rw [← relax_comp (le_suppAt S c.U) (pointAt S hy),Cx.Hom.comp_f,AddMonoidHom.comp_apply]
  exact ⟨hz.map _,by rw [← p.stalk_cl y c hy, ← e,relaxH_apply,Cx.Hom.H_cl _ hz]⟩

def orientZ (p : PureSupport r S) (R : Type) [CommRing R] :
    H R (supp S) (2*r) :=
  p.exists_boxOrientation.choose

lemma stalk_orientZ (x : S) :
    relaxH (le_suppAt S {x.val}) (p.orientZ R) = p.stalkIso x _ (stdTheta R r) :=
  p.exists_boxOrientation.choose_spec x

lemma bij_supp (i : ℤ) : Bijective (readSub (A := R) (S := Sᶜ) (i := i)) :=
  bijective_readSub (.sub_open p.closed.isOpen_compl) _

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma orientZ_isTheta : IsTheta r S (readSub (p.orientZ R)) := by
  intro x hx z hz
  obtain ⟨c,u,rfl⟩ := hz.patch
  obtain ⟨W,op,xw,h,eq⟩ := diesAt (S := S) (c.op.mem_nhds u)
    (relaxH (le_suppAt S c.U) (p.orientZ R)) (c.cl p (stdTheta R r)) (by
      rw [relaxH_comp]
      exact (p.stalk_orientZ ⟨x,hx⟩).trans (p.stalk_cl _ c u _).symm)
  let g := c.coord.comp (subIncl h)
  have u' y : subVal W y ∈ c.U := h y.2
  have m : MapsTo g (subVal W ⁻¹' Sᶜ) (punct r) :=
    fun y => c.maps (x := subIncl h y)
  refine ⟨W,op,xw,g,fun _ => rfl,m,?_⟩
  rw [← c.read_cl p (subVal W) u' g (fun _ => rfl) m,
      ← readAt_relax h (subVal W) (fun y => y.2), ← eq, relaxH_comp, readAt_supp]

end PureSupport

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem ThetaPurity.assemblyStep : ThetaPurity where
  exists_theta _ _ _ _ _ _ _ p := ⟨_,p.orientZ_isTheta⟩
  detected {R X} _ _ _ {r S} p {a b} h := by
    obtain ⟨a,rfl⟩ := (p.bij_supp _).2 a
    obtain ⟨b,rfl⟩ := (p.bij_supp _).2 b
    refine congrArg _ ((p.flabby).H_ext p.stalk_low (fun x => ?_))
    obtain ⟨U,op,xu,e⟩ := h x x.property
    change relaxH (le_suppAt S _) a = relaxH (le_suppAt S _) b
    rw [← relaxH_comp (le_suppAt S U) (pointAt S xu),
      ← relaxH_comp (le_suppAt S U) (pointAt S xu)]
    congr 1
    apply (p.around.bijAt op _).1
    rw [readOpen, readAt_supp, readAt_supp]
    exact e

attribute [local instance] ThetaPurity.assemblyStep

namespace PureSupport

variable (p : PureSupport r S)

lemma readSub_orientZ :
    readSub (p.orientZ R) = theta R r S :=
  p.unique_theta p.orientZ_isTheta

lemma pullZH_orientZ (q : PureSupport r T) {f : C(X, Y)}
    (h : Transverse r S T f) :
    pullZH f (pre_rel h.compl) (q.orientZ R) = p.orientZ R := by
  apply (p.bij_supp _).1
  rw [← subPull_readSub _ h.compl,readSub_orientZ,readSub_orientZ,p.subPull_theta R q h]

lemma pull_orient (z : C(X, Cn r)) (m : MapsTo z Sᶜ (punct r))
    (h : ∀ x ∈ S, NormalCoord S x z) :
    pullZH z (pre_rel m) (orient R r) = p.orientZ R := by
  apply (p.bij_supp _).1
  rw [← subPull_readSub _ m, readSub_orient, readSub_orientZ, p.subPull_stdTheta R z m h]

omit [Plots Y] in
lemma patch_orient (c : CoordPatch r S) (f : C(Y, X)) (z : C(Y,Cn r))
    (u : ∀ y, f y ∈ c.U) (e : ∀ y, z y = c.z (f y))
    (m : pre z (rel (punct r)) ≤ pre f (supp S)) :
    pullZH f le_rfl (p.orientZ R) = pullZH z m (orient R r) := by
  have n := fun (x : c.U) (_ : x ∈ subVal c.U ⁻¹' S) =>
    (c.norm x x.2).preimage (f := subVal c.U) (y := x)
      (.subtype_val (c.op.mem_nhds x.2))
  have q := p.subtype c.op
  let k : C(Y,c.U) := ⟨_,f.continuous.subtype_mk u⟩
  obtain rfl : z = c.coord.comp k := ContinuousMap.ext e
  have t := p.normal.transverse_subVal c.op
  have i : pre k (supp (subVal c.U ⁻¹' S)) ≤ pre f (supp S) := le_rfl
  refine (pullZH_comp _ k (pre_rel t.compl) i _).symm.trans ?_
  rw [q.pullZH_orientZ p t, ← q.pull_orient c.coord c.maps n, pullZH_comp]

include p in
lemma orientZ_unique {a : H R (supp S) (2*r)}
    (h : ∀ x ∈ S, ∃ z, NormalCoord S x z ∧ ThetaAt (readSub a) x z) :
    a = p.orientZ R := by
  apply (p.bij_supp _).1
  rw [readSub_orientZ]
  exact p.eq_theta h

omit [Plots X] [Plots Y] in
lemma pre_prod (S : Set X) (T : Set Y) :
    pre (ContinuousMap.fst : C(X × Y, X)) (supp S) *
      pre (ContinuousMap.snd : C(X × Y, Y)) (supp T) ≤ supp (S ×ˢ T) :=
  pre_rel_cross _ _ fun _ h => not_and_or.mp h

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma orientZ_prod (q : PureSupport t T) :
    crossZH _ _ (pre_prod S T) (by omega) (p.orientZ R) (q.orientZ R) =
      (p.prod q).orientZ R := by
  obtain ⟨L,hL⟩ := exists_block R (n := r) (m := t) rfl
  apply (p.prod q).orientZ_unique
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨c,cx⟩ := p.patch hx
  obtain ⟨d,dy⟩ := q.patch hy
  let u := subVal (c.U ×ˢ d.U)
  let f := ContinuousMap.fst.comp u
  let g := ContinuousMap.snd.comp u
  let z := c.coord.comp ⟨_,f.continuous.subtype_mk (fun a => a.2.1)⟩
  let w := d.coord.comp ⟨_,g.continuous.subtype_mk (fun a => a.2.2)⟩
  have mh := pre_cross _ _ (pre_prod S T) u
    (pre_rel (mapsTo_preimage u _))
  have mz : tag z ≤ pre f (supp S) :=
    ⟨subset_univ _,fun a ha => c.maps (x := ⟨_,a.2.1⟩) ha⟩
  have mw : tag w ≤ pre g (supp T) :=
    ⟨subset_univ _,fun a ha => d.maps (x := ⟨_,a.2.2⟩) ha⟩
  have m := (mul_le_mul' mz mw).trans mh
  refine ⟨_,(c.norm x cx).prod (d.norm y dy) L,
    _, c.op.prod d.op, ⟨cx,dy⟩, block L z w, fun _ => rfl,
    ((tag_block L z w).le.trans m).2, ?_⟩
  rw [subPull_readSub,pullZH_cross,crossZH_eq,
      p.patch_orient c f z (fun a => a.2.1) (fun _ => rfl) mz,
      q.patch_orient d g w (fun a => a.2.2) (fun _ => rfl) mw,
      ← crossZH_eq' z w m _ _ _ mz mw mh,
      hL, ← readSub_orient, subPull_readSub]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
include p in
lemma product_eq (q : PureSupport t T) :
    πH R _ _ (theta R (r+t) (S ×ˢ T)) =
      cupH (by omega)
        (pullH R .fst _ (πH R _ _ (theta R r S)))
        (pullH R .snd _ (πH R _ _ (theta R t T))) := by
  rw [← (p.prod q).readSub_orientZ, ← p.orientZ_prod q,
    ← p.readSub_orientZ, ← q.readSub_orientZ, πH_readSub,πH_readSub,πH_readSub,
    crossZH_eq,readAbs_cup (pre_prod S T) (.id _) (fun _ => trivial) (fun _ => trivial),
    readAbs_pullZH,readAbs_pullZH,pullH_readAbs,pullH_readAbs]
  rfl

end PureSupport

namespace CupShift

open Cx

variable {A B C : Cx} {d : ℤ}

/-- Multiply by an even-degree cocycle. -/
def lift (m : Pairing A B C) (s : sign d = 1) (b : B.E d) (hb : B.Cycle b) :
    A ⟶ₖ C.shift d where
  f _ := (m.f rfl).flip b
  comm {i j} h a := by
    change sign d • C.d _ (m.f rfl a b) = m.f rfl (A.d h a) b
    rw [s, one_smul,m.leibniz rfl h rfl, hb.d_zero,map_zero,smul_zero,add_zero]

lemma lift_bij (m : Pairing A B C) (s : sign d = 1)
    (b : B.E d) (hb : B.Cycle b) (i : ℤ) :
    Bijective ((lift m s b hb).H i) ↔
      Bijective (fun a : A.H i => m.H rfl a (B.cl b)) := by
  rw [← (shift.HEquiv C (show i+d=_ from rfl)).bijective.of_comp_iff']
  apply iff_of_eq
  congr 1
  funext a
  obtain ⟨a,ha,rfl⟩ := Cx.cl_surj a
  rw [comp_apply,Pairing.H_cl _ _ ha hb,Hom.H_cl _ ha,shift.HEquiv_cl _ (ha.map _)]
  rfl

lemma flabby {D : Type} [TopologicalSpace D] {A' B' C' : D → Cx}
    {u : ∀ x, A ⟶ₖ A' x} (v : ∀ x, B ⟶ₖ B' x) {w : ∀ x, C ⟶ₖ C' x}
    (m : Pairing A B C) (n : ∀ x, Pairing (A' x) (B' x) (C' x))
    (fa : FlabbyCx u) (fc : FlabbyCx w)
    (sq : ∀ x, m.Maps (n x) (u x) (v x) (w x)) (s : sign d = 1)
    (θ : B.H d)
    (bij : ∀ x i, Bijective (fun a : (A' x).H i => (n x).H rfl a ((v x).H d θ))) (i : ℤ) :
    Bijective (fun a : A.H i => m.H rfl a θ) := by
  obtain ⟨b,hb,rfl⟩ := Cx.cl_surj θ
  rw [← lift_bij m s b hb]
  refine fa.qiso (fc.shift d) (lift m s b hb) (fun x => lift (n x) s _ (hb.map (v x)))
    (fun x _ a => (sq x rfl a b).symm) (fun x j => ?_) i
  rw [lift_bij, ← Hom.H_cl _ hb]
  exact bij x j

end CupShift

namespace Zone

omit [TopologicalSpace X] [Plots X] in
lemma ord_supp (S : Set X) : ord S * supp S ≤ supp S :=
  mul_rel_le (by simp)

omit [TopologicalSpace X] [Plots X] in
lemma ord_at (S T : Set X) : ord T * suppAt S T ≤ suppAt S T :=
  ⟨by simp [suppAt]; tauto_set,subset_union_right⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit [Plots X] in
lemma ord_gen (hX : BettiRegular X) (x : X) :
    Cx.SingleGen R (relaxH (ord_le_ord (subset_univ {x})) (unitZ R X)) := by
  apply (Cx.SingleGen.map_iff _
    (bijective_readOrd (.sub_reg hX (S := {x}) .discrete)) _).mpr
    (singleGen_const R)
  rw [readOrd, readAbs_relax]
  exact readAbs_unit _

omit [Plots X] in
lemma cup_point_bij (hX : BettiRegular X) (x : X)
    {d : ℤ} {a : H R (suppAt S {x}) d} (g : Cx.SingleGen R a) (e : i+d=j) :
    Bijective (fun z => cupZH (ord_at S {x}) e z a) := by
  have u := ord_gen (R := R) hX x
  by_cases ne : i = 0
  · subst i
    obtain rfl : j = d := by omega
    rw [← u.gen.of_comp_iff]
    simp only [comp_def,map_smul,LinearMap.smul_apply,cup_relaxH_left]
    erw [unit_cupZH]
    exact g.gen
  · exact ⟨fun _ _ _ => (u.van i ne).allEq .., fun _ => ⟨0,(g.van j (by omega)).allEq ..⟩⟩

end Zone

namespace PureSupport

variable (p : PureSupport r S)

lemma thomZ_bij (h : i+2*r=j) :
    Bijective (fun z => cupZH (ord_supp S) h z (p.orientZ R)) := by
  have := p.regular.metrizable
  subst j
  refine CupShift.flabby (fun x : S => relax (le_suppAt S {x.val}))
    (cupZ R (ord_supp S)) (fun x => cupZ R (ord_at S {x.val}))
    (flabby_ord_singleton S) p.flabby (fun x => cupZ_pull _ _ (.id X) _ _ _)
    (by rw [two_mul, Cx.sign_add, Cx.sign_mul_self])
    (p.orientZ R) (fun x j => ?_) i
  rw [← relaxH_apply,p.stalk_orientZ x]
  exact cup_point_bij p.regular x (p.stalk_gen x) rfl

def ordEquiv (p : PureSupport r S) (R : Type) [CommRing R] (i : ℤ) :
    H R (ord S) i ≃ₗ[R] cohom R S i :=
  LinearEquiv.ofBijective _ (bijective_readOrd (.sub_reg p.regular p.regular_sub) _)

def isoZ (p : PureSupport r S) (R : Type) [CommRing R] (h : i+2*r=j) :
    cohom R S i →ₗ[R] subH R Sᶜ j :=
  readSub ∘ₗ (cupZH (ord_supp S) h).flip (p.orientZ R) ∘ₗ
    (p.ordEquiv R i).symm.toLinearMap

lemma isoZ_bij (h : i+2*r=j) : Bijective (p.isoZ R h) :=
  (p.bij_supp j).comp ((p.thomZ_bij h).comp (p.ordEquiv R i).symm.bijective)

lemma isoZ_read (h : i+2*r=j) (x : H R (ord S) i) :
    p.isoZ R h (readOrd x) = readSub (cupZH (ord_supp S) h x (p.orientZ R)) := by
  change p.isoZ R h (p.ordEquiv R i x) = _
  simp [isoZ]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma isoZ_isThom (h : i+2*r=j) : IsThom r S h (p.isoZ R h) := by
  intro U _ u n v e x
  obtain ⟨a,rfl⟩ := ((Models.of_open u n.embed rfl).bijective i).2 x
  have le : S ⊆ range u := by simpa using n.cover
  have q : ord (range u) * supp S ≤ supp S := mul_rel_le n.cover
  have g : pullH R v i (readAbs (ord (range u)) u (fun x => mem_range_self x) a) =
      readOrd (relaxH (ord_le_ord le) a) := by
    rw [pullH_readAbs,readOrd,readAbs_relax]
    simp only [e]
  rw [g,isoZ_read,cup_relaxH_left, ← p.readSub_orientZ]
  exact (n.read_cup h q (.id _) (fun x => mem_range_self x) (fun _ => trivial)
    (fun _ => trivial) (fun x => x.2) (fun x => x.2) a _).symm

end PureSupport

theorem Purity.assemblyStep : Purity where
  toThetaPurity := ThetaPurity.assemblyStep
  toTautness := Tautness.assemblyStep
  isomorphism _ _ _ _ _ _ _ p _ _ h := ⟨_,p.isoZ_isThom h,p.isoZ_bij h⟩
  prod := by intros; apply PureSupport.product_eq <;> assumption

namespace PureSupport

variable (p : PureSupport r S)

lemma thom_readOrd (h : i+2*r=j) (x : H R (ord S) i) :
    thom R r S h (readOrd x) = readSub (cupZH (ord_supp S) h x (p.orientZ R)) := by
  have := Purity.assemblyStep
  rw [p.unique_isThom (p.isThom R h) (p.isoZ_isThom h),p.isoZ_read]

end PureSupport

end OAI.NumberTheory.Transcendence.Betti
