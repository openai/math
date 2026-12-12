module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.LocalSurj
import OAI.NumberTheory.Transcendence.Deep.PBC.Defect
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.SmoothSpec

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Generator
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.ClosedSupport
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Hirsch
public import OAI.NumberTheory.Transcendence.Deep.Et.CupMore

/-!
# Projective line formula

For prime coefficients the (weak) line generator, assuming PBC, splits
the cohomology. On geometric fibers this uses the identity
`(x*c+y*c) ∪ (x*a-y*a) = 0`
for maps x, y into the projective line, c the generator, a any class.
This is by support and localization on the equalizer.
Then the slant product detects the primitive classes.

Then homotopy invariance and line local surjectivity by supported products.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProjectiveLine

namespace OAI.NumberTheory.Transcendence

open Et CxSh

attribute [local irreducible] CxSh.god CxSh.Arrow.rg

variable {S X Y D : Scheme.{0}}

namespace Et

lemma cup_comm_two {R : Type} [CommRing R] {i k : ℤ} (h : i+2=k)
    (x : cohom R X i) (y : cohom R X 2) :
    cupH h x y = cupH (show 2+i=k from (add_comm ..).trans h) y x := by
  rw [cupH_comm, mul_two, Cx.sign_add, Cx.sign_mul_self, one_smul]

variable {R : Type} [CommRing R] {i j k : ℤ}

lemma pullH_pullH (f : X ⟶ Y) (g : Y ⟶ S) (x : cohom R S i) :
    pullH R f i (pullH R g i x) = pullH R (f ≫ g) i x := by
  rw [pullH_comp, LinearMap.comp_apply]

def SupportedClass (Z : Set X) (x : cohom R X i) : Prop :=
  ∃ u : (cochain R X).E i,
    (cochain R X).Cycle u ∧ (cochain R X).cl u = x ∧ Supported Z u

lemma supportedClass (d : D ⟶ X) [IsClosedImmersion d]
    (x : cohom R X i)
    (h : ∀ {Y : Scheme.{0}} (j : Y ⟶ X),
      (∀ p, j p ∉ Set.range d) → pullH R j i x = 0) :
    SupportedClass (Set.range d) x := by
  let U : X.Opens := ⟨(Set.range d)ᶜ, d.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  exact exists_supported_cycle _ U.ι (by rw [U.range_ι]; exact Set.Subset.rfl)
    _ rfl (Arrow.isPull_const_id _ _) x (h U.ι (fun p => p.prop))

variable [EtIntegralBC.{1}]

lemma cup_stokes (d : D ⟶ X) [IsClosedImmersion d] (h : i+j=k)
    {x : (cochain R X).E i} (hx : (cochain R X).Cycle x) (hs : Supported (Set.range d) x)
    {l : ℤ} {g : j+1=l} {y : (cochain R X).E j}
    (hy : Vanishes (Set.range d) ((cochain R X).d g y))
    (z : cohom R X j) (hz : pullH R d j z = (cochain R D).cl ((pull R d).f j y)) :
    (cochain R X).Cycle ((cupMul X R).f h x y) ∧
      (cochain R X).cl ((cupMul X R).f h x y) = cupH h ((cochain R X).cl x) z :=
  (coeffCupMul X R).god.stokes h ⟨_, coeff_isGE _ _⟩ ⟨_, coeff_isGE _ _⟩ d hx hs hy
    (Arrow.const _ (.id _)) rfl (fun _ => Cx.Hom.qiso_of_bijective _ (Arrow.isPull_const_id _ _ _))
    ⟨_, coeff_isGE _ _⟩ z hz

lemma cup_stokes_right (d : D ⟶ X) [IsClosedImmersion d] (h : j+i=k)
    {x : (cochain R X).E i} (hx : (cochain R X).Cycle x) (hs : Supported (Set.range d) x)
    {l : ℤ} {g : j+1=l} {y : (cochain R X).E j}
    (hy : Vanishes (Set.range d) ((cochain R X).d g y))
    (z : cohom R X j) (hz : pullH R d j z = (cochain R D).cl ((pull R d).f j y)) :
    (cochain R X).Cycle ((cupMul X R).f h y x) ∧
      (cochain R X).cl ((cupMul X R).f h y x) = cupH h z ((cochain R X).cl x) :=
  (coeffCupMul X R).god.stokes_right h ⟨_, coeff_isGE _ _⟩ ⟨_, coeff_isGE _ _⟩ d hx hs hy
    (Arrow.const _ (.id _)) rfl (fun _ => Cx.Hom.qiso_of_bijective _ (Arrow.isPull_const_id _ _ _))
    ⟨_, coeff_isGE _ _⟩ z hz

lemma cup_vanish (d : D ⟶ X) [IsClosedImmersion d] (h : i+j=k)
    {x : cohom R X i} (hs : SupportedClass (Set.range d) x)
    {y : cohom R X j} (hy : pullH R d j y = 0) :
    cupH h x y = 0 := by
  obtain ⟨x,hx,rfl,s⟩ := hs
  obtain ⟨y,yc,rfl⟩ := Cx.cl_surj y
  rw [cupH_cl h hx yc, (cup_stokes d h hx s (g := rfl) (y := y) ?_ 0 ?_).2, map_zero]
  · rw [show (cochain R X).d rfl y = 0 from yc]
    exact fun _ _ => map_zero _
  · change (pull R d).H j _ = _
    rwa [map_zero, ← Cx.Hom.H_cl _ yc, eq_comm]

end Et

namespace EtLineGenerator

variable {n : ℕ} (L : EtLineGenerator n) (z : KummerRoot.On n S)

lemma naturalH (f : X ⟶ S) :
    pullH _ (map f) _ (L.c z) = L.c (z.pull f) := L.natural z f

lemma supported {s : S ⟶ ProjectiveLine S} [IsClosedImmersion s]
    (hs : s ≫ π S = 𝟙 S) (hz : pullH (ZMod n) s 2 (L.c z) = 0) :
    SupportedClass (Set.range s) (L.c z) := by
  apply supportedClass
  intro Y j hj
  have e : pullH (ZMod n) j 2 (L.c z) +
      pullH (ZMod n) (j ≫ π S ≫ s) 2 (L.c z) = 0 :=
    L.apart z (Apart.of_section s hs j hj)
  rwa [← Category.assoc, ← pullH_pullH, hz, map_zero, add_zero] at e

lemma supported_equalizer [(ProjectiveLine S).IsSeparated] {x y : X ⟶ ProjectiveLine S}
    (h : x ≫ π S = y ≫ π S) :
    SupportedClass (Set.range (equalizer.ι x y))
      (pullH (ZMod n) x 2 (L.c z) + pullH (ZMod n) y 2 (L.c z)) := by
  apply supportedClass
  intro Y j hj
  rw [map_add, pullH_pullH, pullH_pullH]
  refine L.apart z ⟨by rw [Category.assoc, Category.assoc, h], ?_⟩
  intro K _ p e
  apply hj p.support
  have w : (p.hom ≫ j) ≫ x = (p.hom ≫ j) ≫ y := by
    rw [Category.assoc, Category.assoc]
    exact congrArg Scheme.pt.hom e
  exact ⟨equalizer.lift _ w (IsLocalRing.closedPoint K), by
    erw [← Scheme.Hom.comp_apply, equalizer.lift_ι]; rfl⟩

variable [EtIntegralBC.{1}] {i : ℤ}

lemma diagonal [(ProjectiveLine S).IsSeparated] {x y : X ⟶ ProjectiveLine S}
    (h : x ≫ π S = y ≫ π S) (a : cohom (ZMod n) (ProjectiveLine S) i)
    (ha : pullH _ (center S 0) i a = 0) :
    cupH rfl (pullH (ZMod n) x 2 (L.c z)) (pullH _ y i a) =
      cupH rfl (pullH (ZMod n) y 2 (L.c z)) (pullH _ x i a) := by
  have v := cup_vanish _ rfl
    (L.supported z (center_π _ _) (L.lands z (lands_center _ _))) ha
  have d := cup_vanish _ rfl (L.supported_equalizer z h)
    (y := pullH _ y i a - pullH _ x i a)
    (by rw [map_sub, pullH_pullH, pullH_pullH, equalizer.condition, sub_self])
  rwa [map_add, LinearMap.add_apply, map_sub, map_sub,
    ← pullH_cupH x, ← pullH_cupH y, v, map_zero, map_zero, sub_zero, zero_sub,
    ← sub_eq_add_neg, sub_eq_zero] at d

variable [EtProperBaseChange.{0}] [Fact n.Prime]

lemma split_geom {K : Type} [Field K] [IsAlgClosed K] (z : KummerRoot.On n (Sp K)) :
    LineSplit (π _) (L.c z) := by
  let p := (OverPoint.ofPoint (default : Sp K)).center
  refine Hirsch.primitive_split _ _ (isStrictCenter_field p).etCenter (L.ne z)
    _ (center_π _ 0) (L.lands z (lands_center _ _)) ?_
  intro τ hτ hc i a hz ha
  let sq := isPullback_map (π (Sp K))
  refine Hirsch.slant_detect isAddTorsion_of_finite sq
    (fun p => (isStrictCenter_field _).etCenter)
    (add_comm i 2) rfl a (L.c z) (L.c z) a τ hτ hc ha ?_
  rw [cup_comm_two]
  have : (ProjectiveLine (Sp K)).IsSeparated := by
    constructor
    rw [← terminal.comp_from (π (Sp K))]
    infer_instance
  exact L.diagonal z sq.w a hz

theorem split : LineSplit (π _) (L.c z) :=
  LineSplit.of_fiber _ isAddTorsion_of_finite _ fun f =>
    ⟨_,_,_,isPullback_map f, by rw [naturalH]; exact L.split_geom _⟩

end EtLineGenerator

namespace Et

variable {R : Type} [CommRing R] {i : ℤ}

lemma extend_cochain (j : Y ⟶ X) [IsOpenImmersion j]
    {y : (cochain R Y).E i} (hy : (cochain R Y).Cycle y) :
    ∃ x, (pull R j).f i x = y ∧ Vanishes (Set.range j) ((cochain R X).d rfl x) := by
  obtain ⟨x,hx⟩ := (Arrow.isPull_const_id (EtSite.map j) _).rg_surjective_open j rfl i y
  refine ⟨x,hx,vanishes_etale_rg j (Arrow.const (EtSite.map j) (.id _)) rfl (Arrow.isPull_const_id _ _) ?_⟩
  rw [← Cx.Hom.comm, hx]
  exact hy

variable [EtIntegralBC.{1}]

/-- Integration by parts: compare two lifts of a cohomology class with
support away from the boundary. The other cochain need not be closed but
all its error is supported on the boundary; we need EH-one surjectivity
onto the boundary. -/
lemma cup_stokes_equal (d : D ⟶ X) [IsClosedImmersion d]
    (hd : Function.Surjective (pullH R d 1))
    {s t : (cochain R X).E 2}
    (hs : (cochain R X).Cycle s) (ht : (cochain R X).Cycle t)
    (he : (cochain R X).cl s = (cochain R X).cl t)
    (vs : Vanishes (Set.range d) s) (vt : Vanishes (Set.range d) t)
    {a : (cochain R X).E i} (ha : Supported (Set.range d) ((cochain R X).d rfl a))
    (hsa : (cochain R X).Cycle ((cupMul X R).f rfl s a))
    (hta : (cochain R X).Cycle ((cupMul X R).f rfl t a)) :
    (cochain R X).cl ((cupMul X R).f rfl s a) =
      (cochain R X).cl ((cupMul X R).f rfl t a) := by
  rw [← sub_eq_zero, ← Cx.cl_sub hsa hta]
  rw [← sub_eq_zero, ← Cx.cl_sub hs ht, Cx.cl_eq_zero (hs.sub ht)] at he
  have e : (1:ℤ)+1=2 := rfl
  obtain ⟨b,hb⟩ := he.exists_d_eq e
  obtain ⟨z,hz⟩ := hd ((cochain R D).cl ((pull R d).f 1 b))
  obtain ⟨hc,hc'⟩ := cup_stokes_right d (show 1+(i+1)=2+i by omega)
    (Cx.cycle_d rfl a) ha (g := e) (y := b) (by rw [hb]; exact vs.sub vt) z hz
  rw [Cx.cl_d, map_zero] at hc'
  have w := (cupMul X R).leibniz rfl e rfl (show 1+i+1=2+i by omega) b a
  rw [hb, map_sub, AddMonoidHom.sub_apply, Cx.sign_one, neg_one_smul,
    ← sub_eq_add_neg, eq_sub_iff_add_eq] at w
  rw [← w, Cx.cl_add (Cx.cycle_d _ _) hc, Cx.cl_d, hc', add_zero]

end Et

namespace EtLineGenerator

variable {n : ℕ} [EtIntegralBC.{1}] (L : EtLineGenerator n)
  (z : KummerRoot.On n S) {i : ℤ}

local notation "R" => ZMod n
local notation "P" => ProjectiveLine S
local notation "A" => 𝔸(Unit; S)
local notation "j" => ofAffine S 0

lemma section_cup (s : S ⟶ A) (hs : s ≫ A ↘ S = 𝟙 S)
    {y : (cochain R A).E i} (hy : (cochain R A).Cycle y)
    {a : (cochain R P).E i} (hay : (pull R j).f i a = y)
    (ha : Vanishes (Set.range j) ((cochain R P).d rfl a)) :
    ∃ x, (cochain R P).Cycle x ∧ (cochain R P).cl x = L.c z ∧
      Vanishes (Set.range (infty S)) x ∧
      (cochain R P).Cycle ((cupMul P R).f rfl x a) ∧
      (cochain R P).cl ((cupMul P R).f rfl x a) =
        cupH rfl (L.c z) (pullH R (π S) _ (pullH R s _ ((cochain R A).cl y))) := by
  have e : (s ≫ j) ≫ π S = 𝟙 S := by rw [Category.assoc, ofAffine_π]; exact hs
  have : IsClosedImmersion ((s ≫ j) ≫ π S) := by rw [e]; infer_instance
  have : IsClosedImmersion (s ≫ j) := IsClosedImmersion.of_comp _ (π S)
  have sub : Set.range (s ≫ j) ⊆ Set.range j := by
    rintro _ ⟨p,rfl⟩; exact ⟨s p,rfl⟩
  obtain ⟨x,hx,vx,sx⟩ := L.supported z e (L.lands z ((lands_ofAffine _ _).comp _))
  refine ⟨x,hx,vx,sx.mono ?_,?_⟩
  · rw [range_infty, ← range_ofAffine]
    exact Set.compl_subset_compl.mpr sub
  · rw [← vx]
    apply cup_stokes (s ≫ j) rfl hx sx (ha.mono sub)
    rw [pullH_pullH, e, pullH_id, LinearMap.id_apply, pull_comp, Cx.Hom.comp_f,
      AddMonoidHom.comp_apply, hay]
    exact Cx.Hom.H_cl _ hy

variable [EtProperBaseChange.{0}] [Fact n.Prime]

include L z

lemma section_equal (s t : S ⟶ A)
    (hs : s ≫ A ↘ S = 𝟙 S) (ht : t ≫ A ↘ S = 𝟙 S)
    (v : cohom R A i) :
    pullH R s i v = pullH R t i v := by
  obtain ⟨y,hy,rfl⟩ := Cx.cl_surj v
  obtain ⟨a,e,h⟩ := extend_cochain j hy
  obtain ⟨x,hx,vx,sx,hxa,vxa⟩ := L.section_cup z s hs hy e h
  obtain ⟨u,hu,vu,su,hua,vua⟩ := L.section_cup z t ht hy e h
  apply (L.split z).cup_injective (add_comm i 2)
  change cupH (add_comm i 2) _ _ = cupH (add_comm i 2) _ _
  rw [cup_comm_two, cup_comm_two (i := i), ← vxa, ← vua]
  apply cup_stokes_equal (infty S) _ hx hu (vx.trans vu.symm) sx su _ hxa hua
  · exact fun b => ⟨pullH R (π S) _ b, by rw [pullH_pullH,center_π,pullH_id]; rfl⟩
  · rw [range_infty, ← range_ofAffine, Supported, compl_compl]
    exact h

lemma homotopy : (pull R (A ↘ S)).Qiso := by
  intro i
  let f := A ↘ S
  let s : S ⟶ A := AffineSpace.homOfVector (𝟙 S) 0
  have e : s ≫ f = 𝟙 S := by simp [s,f]
  have l : Function.LeftInverse (pullH R s i) (pullH R f i) := by
    intro x; rw [pullH_pullH, e, pullH_id]; rfl
  refine ⟨l.injective,fun x => ⟨pullH R s i x, ?_⟩⟩
  have sq := AffineSpace.isPullback_map (n := Unit) f
  obtain ⟨a,ea,ha⟩ := sq.exists_lift (f ≫ s) (𝟙 A)
    (by rw [Category.assoc,e,Category.id_comp,Category.comp_id])
  obtain ⟨b,eb,hb⟩ := sq.exists_lift (𝟙 A) (𝟙 A) rfl
  have h := L.section_equal (z.pull f) a b ha hb (pullH _ (AffineSpace.map _ f) i x)
  rw [pullH_pullH, pullH_pullH, ea, eb, pullH_id, LinearMap.id_apply, ← pullH_pullH] at h
  exact h

end EtLineGenerator

theorem EtHomotopy.assemblyStep [EtIntegralBC.{1}] [EtProperBaseChange.{0}]
    [EtHasLineGenerator] : EtHomotopy where
  qiso {K} _ _ _ f {n} hn := by
    apply qiso_pull_zmod _ (Nat.pos_of_ne_zero (fun h : n = 0 => hn (by rw [h,Nat.cast_zero])))
    intro p hp hd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨z⟩ := KummerRoot.nonempty_of_sepClosed (ne_zero_of_dvd_ne_zero hn (Nat.cast_dvd_cast hd))
    exact (EtHasLineGenerator.nonempty p hp.one_lt).some.homotopy (z.sp.pull f)

namespace Transfer

variable {Z Xt V W : Scheme.{0}}
variable {n : ℕ} {i j k : ℤ}

local notation "R" => ZMod n

abbrev B (n : ℕ) (m : Xt ⟶ X) :=
  (EtSite.map m).Rpush (coeff (ZMod n) Xt)

abbrev a (n : ℕ) (f : Y ⟶ X) : (coeff (ZMod n) X).Arrow (coeff (ZMod n) Y) :=
  .const (EtSite.map f) (.id _)

lemma comp_a (n) (f : Y ⟶ X) (g : Z ⟶ Y) :
    (a n g).comp (a n f) = a n (g ≫ f) :=
  Arrow.ext (EtSite.map_comp g f).symm (fun _ => heq_of_eq (by change (Cx.Hom.id _).comp (.id _) = .id _; simp))

lemma linear {F : CxSh (EtSite X)} {G : CxSh (EtSite Y)}
    [F.Scalar R] [G.Scalar R] (k : F.Arrow G) : k.Linear R :=
  by
    intro p i r x
    obtain ⟨s,rfl⟩ := ZMod.intCast_surjective r
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]

lemma bound : (coeff R X).BoundedBelow := ⟨_, coeff_isGE _ _⟩

lemma bbound {m : Xt ⟶ X} : (B n m).BoundedBelow := bound.Rpush _

lemma torsion [NeZero n] {m : Xt ⟶ X} : (B n m).IsTorsion := by
  intro p i x
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, NeZero.pos n, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul R, ZMod.natCast_self, zero_smul]

abbrev r (n : ℕ) (m : Xt ⟶ X) :=
  (EtSite.map m).Rcounit (coeff (ZMod n) Xt)

lemma descends (m : Xt ⟶ X) (t : Z ⟶ Xt)
    (x : cohom R Z i) (b : (B n m).Rsections.H i)
    (hx : ((a n t).god.comp (r n m)).rg.H i b = (coeff R Z).augment.rg.H i x) :
    ∃ w, pullH R t i w = x := by
  obtain ⟨w,hw⟩ := ((coeff R Xt).god_intoRsections_qiso bound i).2 ((r n m).rg.H i b)
  refine ⟨w, ((coeff R Z).god_intoRsections_qiso bound i).1 ?_⟩
  rw [(coeff R Z).augment_rg_H bound] at hx
  change (coeff R Z).god.intoRsections.H i ((a n t).rg.H i w) = _
  rw [← hx, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, Arrow.god_rg_into,
    Arrow.rg_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply, hw, Cx.Hom.comp_H]
  rfl

/-- Transfer through a proper comparison and a local comparison.
The properness itself is not needed in this abstract form.

    W  →  Z  →  Xt
    ↓     ↓     ↓
    V  →  Y  →  X

Assume ultimate BC for pushing Xt to X against V → X, and comparison
of sections of the pushforward over X and Y. Then for a class on Y
supported on V, any product by this class on Z descends from Xt.
-/
lemma product [EtIntegralBC.{1}]
    {d : V ⟶ Y} [IsClosedImmersion d] {e : W ⟶ Z} [IsClosedImmersion e]
    {u : Y ⟶ X} {t : Z ⟶ Xt} {h : W ⟶ V} {f : Z ⟶ Y} {m : Xt ⟶ X}
    (left : h ≫ d = e ≫ f) (right : t ≫ m = f ≫ u)
    (support : f ⁻¹' Set.range d ⊆ Set.range e)
    (sq : IsPullback (e ≫ t) h m (d ≫ u))
    (bc : Geom.BaseChange (EtSite.cart sq) (coeff R Xt))
    (compare : (EtSite.map u).Compare (B n m))
    (deg : i+j=k)
    (x : cohom R Y i) (hs : SupportedClass (Set.range d) x) (y : cohom R Z j) :
    ∃ w, pullH R t k w = cupH deg (pullH R f i x) y := by
  let F := (EtSite.map u).pullCx (B n m)
  let s : (B n m).Arrow F := (EtSite.map u).pullCxArrow _
  have sp : s.IsPull := (EtSite.map u).isPull_pullCxArrow _
  let b : F.Arrow (coeff R Z).god :=
    sp.factor ((a n t).god.comp (r n m)) (EtSite.map f) (by
      change (EtSite.map m).comp (EtSite.map t) = (EtSite.map u).comp (EtSite.map f)
      rw [← EtSite.map_comp, ← EtSite.map_comp, right])
  have eb : b.comp s = (a n t).god.comp (r n m) := sp.factor_comp ..
  let p : (B n m).Arrow (B n h) :=
    (a n (e ≫ t)).Rpush _ _ _ (EtSite.cart sq)
  let q : F.Arrow (B n h) := sp.factor p (EtSite.map d) (EtSite.map_comp d u)
  have eq : q.comp s = p := sp.factor_comp ..
  have hq : q.Qiso := by
    have h' : s.Qiso := fun _ => Cx.Hom.qiso_of_bijective _ (sp _)
    apply h'.cancel_right
    rw [eq]
    exact bc.arrow _ rfl (Arrow.isPull_const_id _ _)
  have w : (r n h).comp q = (a n e).god.comp b := by
    refine sp.cancel ?_ ?_
    · change (EtSite.map d).comp (EtSite.map h) = (EtSite.map f).comp (EtSite.map e)
      rw [← EtSite.map_comp, ← EtSite.map_comp, left]
    · rw [Arrow.comp_assoc, Arrow.comp_assoc (a n e).god, eb, eq, ← Arrow.comp_assoc (a n e).god,
        ← Arrow.god_comp, comp_a]
      exact Arrow.Rcounit_Rpush ..
  have h' : (a n e).Qiso := fun _ => Cx.Hom.qiso_of_bijective _ (Arrow.isPull_const_id _ _ _)
  have hf : F.BoundedBelow := bbound.pullCx _
  obtain ⟨x,hx,rfl,sx⟩ := hs
  obtain ⟨v,hv⟩ := (linear (n := n) b).maps_scalarPair.lift_product
    hf hf bound.god bound.god d e (fun p hp hd => hp (support hd))
    q rfl hq (a n e).god rfl (h'.god_of_bounded bound bound)
    bbound bound.god _ w (Geom.Rcounit_rg_qiso _ bound)
    deg hx sx ((coeff R Z).augment.rg.H j y)
  obtain ⟨v,rfl⟩ := (compare k).2 v
  refine descends m t _ v ?_
  rw [← eb, Arrow.rg_comp, Cx.Hom.comp_H, Hirsch.aug_cupH]
  exact hv

end Transfer

namespace EtLineGenerator

variable [EtIntegralBC.{1}] [EtProperBaseChange.{0}] [EtProperBaseChange.{1}]
  [EtLocalBC.{0}] {ℓ : ℕ} [Fact ℓ.Prime]
  (L : EtLineGenerator ℓ)

include L

lemma local_surj {V T W : Scheme.{0}} (z : KummerRoot.On ℓ S)
    {x : V ⟶ ProjectiveLine S} [StrictUniqueLift x]
    {i : Fin 2} (hx : Lands x i)
    {v : V} (hv : IsStrictCenter v) (hs : IsStrictCenter (π S (x v)))
    {g : T ⟶ S} [QuasiCompact g] [QuasiSeparated g]
    {y : W ⟶ ProjectiveLine T} {h : W ⟶ V}
    (sq : IsPullback y h (map g) x) (n : ℤ) :
    Function.Surjective (pullH (ZMod ℓ) (y ≫ π T) n) := by
  let u := x ≫ π S
  let t := y ≫ π T
  have w : t ≫ g = h ≫ u := by
    unfold t u
    rw [Category.assoc, ← map_π, ← Category.assoc, sq.w, Category.assoc]
  have right : map t ≫ map g = map h ≫ map u := by rw [← map_comp, w, map_comp]
  obtain ⟨d,dx,hd⟩ := (isPullback_map u).exists_lift x (𝟙 V) (by rw [Category.id_comp])
  obtain ⟨e,ey,he⟩ := (isPullback_map t).exists_lift y (𝟙 W) (by rw [Category.id_comp])
  have left : IsPullback e h (map h) d := by
    refine IsPullback.of_right ?_ ?_ (isPullback_map h).flip
    · rw [hd, he]; exact IsPullback.of_horiz_isIso (by simp)
    · apply (isPullback_map u).hom_ext
      · rw [Category.assoc, ← right, ← Category.assoc, ey, sq.w, Category.assoc h, dx]
      · rw [Category.assoc, map_π, ← Category.assoc, he, Category.assoc h, hd]; simp
  have range : Set.range e = map h ⁻¹' Set.range d := by
    simpa using Scheme.image_preimage_eq_of_isPullback left.flip Set.univ
  have : IsClosedImmersion (d ≫ π V) := by rw [hd]; infer_instance
  have : IsClosedImmersion d := IsClosedImmersion.of_comp d (π V)
  have : IsClosedImmersion e := MorphismProperty.of_isPullback left.flip inferInstance
  have : QuasiCompact (map g) :=
    MorphismProperty.of_isPullback (isPullback_map g).flip inferInstance
  have : QuasiSeparated (map g) :=
    MorphismProperty.of_isPullback (isPullback_map g).flip inferInstance
  have whole : IsPullback (e ≫ map t) h (map g) (d ≫ map u) := by rwa [dx, ey]
  have : StrictUniqueLift (d ≫ map u) := dx.symm ▸ inferInstanceAs (StrictUniqueLift x)
  have supp := L.supported (z.pull u) hd
    (L.lands _ ((lands_map_iff u d i).mp (by rwa [dx])))
  intro a
  obtain ⟨b,hb⟩ := Transfer.product left.w.symm right (le_of_eq range.symm) whole
    (EtLocalBC.bc whole Transfer.bound)
    (EtProperBaseChange.compare (isPullback_map u) hs hv rfl Transfer.bbound Transfer.torsion)
    rfl _ supp (pullH _ (π W) _ a)
  apply (L.split (z.pull g)).descent (L.split _) _ _ (map_π t) (L.naturalH _ _)
    (add_comm n 2) b a
  rw [hb, cup_comm_two (i := n), ← L.naturalH z u, pullH_pullH,
    ← right, ← pullH_pullH, naturalH, naturalH]

end EtLineGenerator

theorem EtLineLocalSurj.assemblyStep [EtIntegralBC.{1}] [EtProperBaseChange.{0}]
    [EtProperBaseChange.{1}] [EtLocalBC.{0}] [EtHasLineGenerator] :
    EtLineLocalSurj :=
  ⟨fun {ℓ} hp =>
    (EtHasLineGenerator.nonempty ℓ hp.out.one_lt).some.local_surj⟩

end OAI.NumberTheory.Transcendence
