module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformSplit
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.LocalSurj
import OAI.NumberTheory.Transcendence.Deep.Et.FiniteCell

/-!
# Line step

For line tube cohomology, pull from the base tube is injective: over
strictly local base, given a class disappearing on the tube upstairs,
there is an étale neighborhood where its edge image is zero. This
neighborhood admits a section over the base. Thus the class was zero.

Hence by prime-coefficient line-local-surjectivity, pull is an
isomorphism for prime powers.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform

namespace Line

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjectiveLine
open Near
open Polynomial
open Function (Injective Bijective)
open IsLocalRing

variable {Y : Scheme.{0}}

lemma neighborhood {n : ℕ} {i : ℤ} (v : H n i Y) (p : Y.GeomPt)
    (h : edge n i p v = 0) :
    ∃ U : Y.EtChart, p.center ∈ Set.range U.hom ∧
      ∀ q : Y.GeomPt, q.Lift U.hom → edge n i q v = 0 := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj v
  let f := EtSite.map (Gen.j Y)
  let s := (f.globalToPush (M n Y).god).f i x
  obtain ⟨W,w,t,ht,-⟩ := (Sh.const (EtSite Y) Unit).sheets.exists_good (p := p) ()
  have hg : ((N n Y).H i).sheets.Good (U := W)
      (fun q _ => edge n i q ((M n Y).Rsections.cl x)) :=
    ((N n Y).good_cl i (s.map ht)
      (fun q _ => hx.map (f.toStalk (M n Y) q))).congr
        (fun q _ => (Cx.Hom.H_cl (f.toStalk (M n Y) q) hx).symm)
  obtain ⟨U,u,a,-,e⟩ := ((N n Y).H i).sheets.local_eq hg
    (((N n Y).H i).sheets.good_zero W) w h
  exact ⟨U,⟨_, OverPoint.Lift.apply_center_up u⟩,e⟩

section
variable {R : Type} [CommRing R] [StrictHenselian R]

lemma infinite_sep (K : Type) [Field K] [IsSepClosed K] : Infinite K := by
  by_contra! h
  have : PerfectField K := inferInstance
  have : Infinite K := inferInstance
  exact _root_.not_finite K

lemma section_line (V : Set (ProjectiveLine (Sp R))) (hV : IsOpen V)
    (z) (hz : z ∈ V) (hc : π (Sp R) z = closedPoint R) :
    ∃ s, s ≫ π (Sp R) = 𝟙 _ ∧ s (closedPoint R) ∈ V := by
  obtain ⟨i,hi⟩ := exists_mem_chart z
  obtain ⟨w,rfl⟩ : z ∈ Set.range (ofPoly R i) := (range_ofPoly R i).symm.subset hi
  obtain ⟨_,⟨f,rfl⟩,hw,hf⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show w ∈ (ofPoly R i) ⁻¹' V from hz) (hV.preimage (ofPoly R i).continuous)
  have hmw : (maximalIdeal R).map C ≤ w.asIdeal := by
    rw [← Scheme.Hom.comp_apply, ofPoly_π] at hc
    exact Ideal.map_le_iff_le_comap.mpr (congrArg PrimeSpectrum.asIdeal hc).ge
  have : IsSepClosed (ResidueField R) := StrictHenselian.sepClosed
  have : Infinite (ResidueField R) := infinite_sep _
  change R[X] at f
  obtain ⟨a,ha⟩ : ∃ a, f.eval a ∉ maximalIdeal R := by
    by_contra! h
    have e : f.map (residue R) = 0 := by
      apply Polynomial.funext
      intro x
      obtain ⟨a,rfl⟩ := residue_surjective x
      rw [eval_map_apply, eval_zero]
      exact (residue_eq_zero_iff _).mpr (h a)
    exact hw (hmw (Ideal.mem_map_C_iff.mpr (fun j => (residue_eq_zero_iff _).mp (by
      rw [← coeff_map, e, coeff_zero]))))
  refine ⟨Sp.map (evalRingHom a) ≫ ofPoly R i, ?_, hf ha⟩
  rw [Category.assoc, ofPoly_π, ← Sp.map_comp,
    show (evalRingHom a).comp C = RingHom.id R by ext; simp, Sp.map_id]

open Limits

lemma section_value (U : (ProjectiveLine (Sp R)).EtChart) (z)
    (hz : z ∈ Set.range U.hom) (hc : π (Sp R) z = closedPoint R) :
    ∃ t, (t ≫ U.hom) ≫ π (Sp R) = 𝟙 _ := by
  obtain ⟨s,e,hs⟩ := section_line _ U.hom.isOpenMap.isOpen_range z hz hc
  obtain ⟨w,hw⟩ : closedPoint R ∈ Set.range (pullback.fst s U.hom) := by
    rw [Scheme.Pullback.range_fst]; exact hs
  obtain ⟨t,ht,_⟩ := (isStrictCenter_closedPoint R).section_through _ w hw
  exact ⟨t ≫ pullback.snd _ _, by
    rw [Category.assoc t, ← pullback.condition, ← Category.assoc t,
      ht, Category.id_comp,e]⟩

variable [EtLocalBC.{0}]

lemma injective (p : (ProjectiveLine (Sp R)).GeomPt)
    (hp : π (Sp R) p.center = closedPoint R) (n) (i) :
    Injective (pull n i (p.locMap ≫ π (Sp R))) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [pull_comp] at hx
  obtain ⟨U,hu,h⟩ := neighborhood _ p (edge_zero _ _ hx)
  obtain ⟨t,ht⟩ := section_value U p.center hu hp
  obtain ⟨q,hq⟩ := OverPoint.center_surjective (X := Sp R) (closedPoint R)
  have hq' : IsStrictCenter q.center := by rw [hq]; exact isStrictCenter_closedPoint R
  have bij : Bijective (edge n i (q : (Sp R).GeomPt)) :=
    (EtSite.map _).toStalk_qiso _ hq'.etCenter i
  have qlift : (q.push (t ≫ U.hom)).Lift U.hom := ⟨_, Category.assoc q.hom t U.hom⟩
  apply bij.1
  rw [← pull_id x, ← ht, pull_comp, edge_stalk n i _ rfl,
    h _ qlift, map_zero, map_zero]

omit [EtLocalBC.{0}] in
lemma surj_prime [EtLineLocalSurj] (p : (ProjectiveLine (Sp R)).GeomPt)
    (hp : π (Sp R) p.center = closedPoint R)
    (n : ℕ) [Fact n.Prime] (z : KummerRoot.On n (Sp R)) (i : ℤ) :
    Function.Surjective (pull n i (p.locMap ≫ π (Sp R))) := by
  have sq := isPullback_map (Gen.j (Sp R))
  have big := Gen.pb (p.locMap ≫ π (Sp R))
  obtain ⟨a,ha,hb⟩ := sq.exists_lift (Gen.j _ ≫ p.locMap) (Gen.map _)
    (by rw [Category.assoc]; exact big.w.symm)
  have small : IsPullback a (Gen.j _) (ProjectiveLine.map (Gen.j (Sp R))) p.locMap :=
    .of_right (by rw [hb]; exact big) ha sq.flip
  obtain ⟨j,hj⟩ := exists_mem_chart (p.locMap p.locPt.center)
  have hx : Lands p.locMap j := fun x _ =>
    (p.strict_loc.specializes x).mem_open (p.locMap ⁻¹ᵁ chart _ j).isOpen hj
  unfold pull
  rw [← hb]
  refine EtLineLocalSurj.surj z hx p.strict_loc ?_ small i
  rw [← OverPoint.center_push, p.push_locPt, hp]
  exact isStrictCenter_closedPoint R

open Deep.ATower

omit [EtLocalBC.{0}] in
lemma upgrade {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ) [Fact n.Prime]
    (h : (Et.pull (ZMod n) f).Qiso)
    (a : ℕ) (ha : 1 ≤ a) :
    (Et.pull (ZMod (n^a)) f).Qiso := by
  have h : (Et.pull (ZMod (n^1)) f).Qiso := by rw [pow_one]; exact h
  induction a,ha using Nat.le_induction with
  | base => exact h
  | succ a ha ih =>
    let s (T) := Et.shortExact_post T (inc_injective n a 1) (inc_exact n a 1)
      (base_surjective n _)
    exact ((s Y).maps (s X) (Et.pull _ f) (Et.pull _ f) (Et.pull _ f)
      (Et.post_pull ..) (Et.post_pull ..)).mid ih h

lemma bij [EtLineLocalSurj] (p : (ProjectiveLine (Sp R)).GeomPt)
    (hp : π (Sp R) p.center = closedPoint R)
    (n : ℕ) [Fact n.Prime] (z : KummerRoot.On n (Sp R))
    (a : ℕ) (ha : 1 ≤ a) (i : ℤ) :
    Bijective (pull (n^a) i (p.locMap ≫ π (Sp R))) :=
  upgrade _ n (fun j => ⟨injective p hp _ j, surj_prime p hp _ z j⟩) a ha i

end

variable [EtLocalBC.{0}] [EtLineLocalSurj]

lemma line {X : Scheme.{0}} (f : X ⟶ Y)
    (j : X ⟶ ProjectiveLine Y) [Etale j] (e : j ≫ π Y = f)
    (n : ℕ) [Fact n.Prime] (z : KummerRoot.On n Y)
    (a : ℕ) (ha : 1 ≤ a) (x : X.GeomPt) (i : ℤ) :
    Bijective (pull (n^a) i (x.mapLoc f)) := by
  let y := x.push f
  obtain ⟨g,u,v⟩ := (isPullback_map y.locMap).exists_lift
    (x.locMap ≫ j) (x.mapLoc f) (by rw [Category.assoc, e]; exact (x.mapLoc_locMap f).symm)
  have : StrictUniqueLift (ProjectiveLine.map y.locMap) :=
    StrictUniqueLift.base_change (isPullback_map _).flip
  have : StrictUniqueLift (g ≫ ProjectiveLine.map y.locMap) := by rw [u]; infer_instance
  have := StrictUniqueLift.of_comp g (ProjectiveLine.map y.locMap)
  let q := x.locPt
  let p := q.push g
  have hp : p.push (π y.loc) = y.locPt := by
    rw [show p = q.push g from rfl, ← q.push_comp, v]
    exact x.push_mapLoc f
  have hc : π y.loc p.center = closedPoint y.O := by
    rw [← p.center_push, hp, OverPoint.center_locPt]
  have h := bij p hc n (z.pull y.locMap) a ha i
  have hb : q.mapLoc g ≫ p.locMap ≫ π y.loc = q.locMap ≫ x.mapLoc f := by
    rw [← Category.assoc, q.mapLoc_locMap g, Category.assoc,v]
  have eq : pull (n^a) i q.locMap ∘ pull (n^a) i (x.mapLoc f) =
      pull (n^a) i (q.mapLoc g) ∘ pull (n^a) i (p.locMap ≫ π y.loc) := by
    funext t
    rw [Function.comp_apply, Function.comp_apply, ← pull_comp, ← pull_comp, hb]
  have := q.locMap_isIso x.strict_loc
  exact ((pull_bij q.locMap).of_comp_iff' _).mp
    (eq.symm ▸ (pull_bij (q.mapLoc g)).comp h)

end Line

open CategoryTheory AlgebraicGeometry

namespace Setup

variable {B X Y : Scheme.{0}}

/-- Only prime power orders with a choice of primitive root for the
underlying prime are needed here. -/
@[expose] public def PrimeOrders (S : Setup B) : Prop :=
  ∀ g : S.G, ∃ (p a : ℕ), p.Prime ∧ 1 ≤ a ∧ S.n g = p^a ∧ Nonempty (KummerRoot.On p B)

public lemma NiceDegree.line [EtLocalBC.{0}] [EtLineLocalSurj]
    {S : Setup B} (hp : S.PrimeOrders) {p : Y ⟶ B} [IsFP p]
    (f : X ⟶ Y) [IsFP (f ≫ p)]
    (j : X ⟶ ProjectiveLine Y) [Etale j] (e : j ≫ ProjectiveLine.π Y = f)
    {r : ℕ} (h : S.NiceDegree p r) :
    S.NiceDegree (f ≫ p) r := by
  obtain ⟨k,h⟩ := h
  refine ⟨k, ?_⟩
  filter_upwards [h,S.motion.comm (f ≫ p) p f rfl] with g hg he
  intro x hx hfix
  have hf := fixed he hfix rfl
  refine (good_iff (loc_comm he rfl hfix hf) ?_).mpr
    (hg (x.push f) (push_focus f hx) hf)
  obtain ⟨n,a,hn,ha,E,⟨z⟩⟩ := hp g
  rw [E]
  let : Fact n.Prime := ⟨hn⟩
  exact Line.line f j e n (z.pull p) a ha x r

end Setup

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform
