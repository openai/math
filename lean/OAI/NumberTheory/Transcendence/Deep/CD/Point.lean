module

public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Site.CohomologicalDimension
import OAI.NumberTheory.Transcendence.Deep.CD.Field
import OAI.NumberTheory.Transcendence.Deep.Et.Slice
import OAI.NumberTheory.Transcendence.Geo.Topos.ProductShape
import OAI.NumberTheory.Transcendence.Geo.Topos.ExactTool
import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit
import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
import OAI.NumberTheory.Transcendence.Geo.Topos.AbShift
import OAI.NumberTheory.Transcendence.Geo.Topos.GodShift
import OAI.NumberTheory.Transcendence.Geo.Topos.FiberSeq

/-!
# Direct image from a point in the étale topology

Contribution toward a cohomological dimension bound:
higher direct images from a point vanish in degrees >1
for rational coefficients, and for mod p coefficients when the point
is of characteristic p. Indeed stalks can be tested on étale
charts; this reduces to field cohomology.

Also, the counit even before deriving is an isomorphism,
by localization and the closed immersion case. Used to pass
from a generic point to strictly smaller support.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.CD
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtSite

universe u
variable {X Y : Scheme.{0}} {K : Type} [Field K] {p : ℕ}

@[expose] public section

/-- Encodes two settings: arbitrary base (and rational coefficients);
or characteristic p>0. -/
def Base (p : ℕ) (X : Scheme.{0}) : Prop := p ≠ 0 →
  p.Prime ∧ ∀ (K : Type) [Field K], (Sp K ⟶ X) → CharP K p

lemma Base.pull (h : Base p X) (f : Y ⟶ X) : Base p Y :=
  fun hp => ⟨(h hp).1, fun K _ g => (h hp).2 K (g ≫ f)⟩

/-- Encodes rational (p=0) and p-torsion (p>0). -/
def Coeff (p : ℕ) (A : Type*) [AddCommGroup A] : Prop :=
  (∀ a : A, p • a = 0) ∧
  (p = 0 → ∀ n : ℕ, n ≠ 0 → Function.Bijective (n • · : A → A))

def Good {S : Site} (p : ℕ) (A : AbSh S) : Prop :=
  ∀ x, Coeff p (A.stalk x)

lemma Good.pull {S T : Site} {A : AbSh S} (h : Good p A) (f : Geom T S) :
    Good p (f.pullAb A) := fun x => h (f x)

end

public lemma field (hb : Base p (Sp K)) {A : AbSh (EtSite (Sp K))} (h : Good p A)
    {i : ℤ} (hi : 1 < i) : Subsingleton (A.H i) := by
  by_cases hp : p = 0
  · exact Trace.rational A (fun x => (h x).2 hp) i (by omega)
  · have : Fact p.Prime := ⟨(hb hp).1⟩
    have := (hb hp).2 K (𝟙 _)
    exact AS.vanishing (p := p) A (fun x => (h x).1) i hi

@[expose] public section

def sing {S T : Site} (f : Geom S T) (A : AbSh T) :
    (A.single 0).Arrow ((f.pullAb A).single 0) where
  base := f
  app := (AbSh.single.fromPull 0 f A).app
  map := (AbSh.single.fromPull 0 f A).map

lemma pull_sing {S T : Site} (f : Geom S T) (A : AbSh T) : (sing f A).IsPull :=
  fun _ _ => Function.bijective_id

end

lemma discrete (f : X ⟶ Sp K) [Etale f] (hb : Base p X)
    {A : AbSh (EtSite X)} (h : Good p A) {i : ℤ} (hi : 1 < i) :
    Subsingleton (A.H i) := by
  apply Cx.exact_iff.mpr
  intro z hz
  let P := (A.single 0).rgShape
  have piece (x : X) : ∃ v : (A.single 0).Rsections.E (i-1),
      ∀ w, (∀ q : X.GeomPt, q.center = x → P.ev q _ w = P.ev q _ v) →
        ∀ q : X.GeomPt, q.center = x →
          P.ev q _ ((A.single 0).Rsections.d (sub_add_cancel i _) w) = P.ev q _ z := by
    obtain ⟨L,_,_,_,_,j,_,⟨y,rfl⟩,e⟩ := chart f x
    have : Etale (j ≫ f) := by rw [e]; exact sp_etale
    have := Etale.of_comp j f
    let u := sing (map j) A
    have hm (q) := CxSh.Arrow.match_rg (t := u) q ((pull_sing _ _).dataMap_etale j rfl q)
    obtain ⟨v',e'⟩ := (Cx.bdry_iff (sub_add_cancel i 1) _).mp
      (Cx.exact_iff.mp (field (hb.pull j) (h.pull (map j)) hi) _ (hz.map u.rg))
    obtain ⟨v,rfl⟩ := Cx.ProductShape.surjective hm (injective_map j) _ v'
    refine ⟨v, fun w hw q hq => ?_⟩
    obtain ⟨q,rfl⟩ : q ∈ Set.range u.base := by
      obtain ⟨t⟩ := (q.nonempty_lift_iff j).mpr ⟨y,hq.symm⟩
      exact ⟨t.up,t.push_up⟩
    have ew : u.rg.f _ w = u.rg.f _ v :=
      (((map j).pullAb A).single 0).rgShape.ext_ev fun r =>
        ((hm r).eq_iff ..).mpr (hw _ (congrArg j (Subsingleton.elim r.center y)))
    exact ((hm q).eq_iff ..).mp (congrArg _ (by rw [← Cx.Hom.comm, ew, e']))
  choose v hv using piece
  obtain ⟨w,ew⟩ := P.exists_ev (fun q : X.GeomPt => P.ev q _ (v q.center))
  refine (Cx.bdry_iff (sub_add_cancel i 1) _).mpr ⟨w,P.ext_ev fun q => hv q.center w ?_ q rfl⟩
  intro r e
  rw [← e]
  exact ew r

public lemma amplitude (f : Sp K ⟶ X) (hb : Base p (Sp K))
    {A : AbSh (EtSite (Sp K))} (h : Good p A) {i : ℤ} (hi : 1 < i)
    (q) : Subsingleton ((((map f).Rpush (A.single 0)).stalk q).H i) := by
  refine (CxSh.Hom.id ((map f).Rpush _)).test_H_of_chart (.id _) .trivial i ?_ q
  intro U
  change Subsingleton ((((map f).Rpush (A.single 0)).chartCx U).H i)
  let j := pullback.fst f U.hom
  let g := pullback.snd f U.hom
  let sq : IsPullback j g f U.hom := .of_hasPullback ..
  let v := (sing (map j) A).god.push (map f) (map g) (map U.hom) (cart sq)
  have hv : v.IsPull := (push_bc_etale sq _).arrow _ rfl ((pull_sing _ _).god_etale j rfl)
  have r := v.bijective_onSection_of_slice (isSlice_tautPiece U.hom)
  let B := (((map j).pullAb A).single 0).god
  have : Subsingleton (B.globalCx.H i) := discrete j (hb.pull j) (h.pull (map j)) hi
  exact ((Cx.Hom.qiso_of_bijective _ ((map g).pushGlobalCx_bijective B) i).1.comp
    (Cx.Hom.qiso_of_bijective _ (fun d => r d (fun t _ => hv t d)) i).1).subsingleton

public lemma outside (f : Y ⟶ X) (A : CxSh (EtSite Y)) {Z : Set X} (hZ : IsClosed Z)
    (hf : ∀ y, f y ∈ Z) {q : X.GeomPt} (hq : q.center ∉ Z) (i) :
    Subsingleton ((((map f).pushCx A).stalk q).E i) := by
  let U : X.Opens := ⟨Zᶜ,hZ.isOpen_compl⟩
  obtain ⟨u⟩ := (q.nonempty_lift_iff U.ι).mpr (by rw [U.range_ι]; exact hq)
  apply (subsingleton_iff_forall_eq 0).mpr
  intro x
  obtain ⟨V,_,g,_,s,rfl⟩ := ((map f).pushCx A).chartEval_surj_over i x (U := Scheme.EtChart.of U.ι) u
  have : s = 0 := by
    apply ((map f).pushSection_bijective A ((EtSite X).yon V) i).1
    refine CxSh.section_ext fun r v => ?_
    have h := ((map f r).nonempty_lift_iff U.ι).mp ⟨(EtSite X).map g _ v⟩
    rw [U.range_ι] at h
    exact (h (hf r.center)).elim
  rw [this, map_zero]

lemma stalk_strict (x : X) : StrictUniqueLift (X.fromSpecStalk x) where
  homExt _ _ _ _ w _ := (cancel_mono (X.fromSpecStalk x)).mp w
  existsLift t ht g a w := by
    obtain ⟨R,_,_,e,he⟩ := (isStrictCenter_iff _).mp ht
    let v : Spec (.of R) ⟶ X := e.hom ≫ g
    have hv : v (IsLocalRing.closedPoint R) ⤳ x := by
      have : g (t default) ∈ Set.range (X.fromSpecStalk x) :=
        ⟨a default, show (a ≫ X.fromSpecStalk x) _ = _ from by rw [w]; rfl⟩
      rw [Scheme.range_fromSpecStalk, ← he] at this
      exact this
    let u := e.inv ≫ Spec.map (Scheme.stalkClosedPointTo v) ≫
      Spec.map (X.presheaf.stalkSpecializes hv)
    have hu : u ≫ X.fromSpecStalk x = g := by
      unfold u
      rw [Category.assoc, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
        Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
      exact e.inv_hom_id_assoc g
    exact ⟨u, hu, (cancel_mono (X.fromSpecStalk x)).mp (by rw [Category.assoc, hu, w])⟩

public abbrev eta (x : X) : Sp (X.residueField x) ⟶ X :=
  X.fromSpecResidueField x

public lemma in_range (q : X.GeomPt) {x : X} (e : q.center = x) :
    q ∈ Set.range (map (eta x)) := by
  have : x = q.hom (IsLocalRing.closedPoint q.Ω) := e.symm.trans (congrArg q.hom (Subsingleton.elim ..))
  rw [this]
  have w := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ X q.hom
  let v : q.Lift (eta _) := ⟨_,w⟩
  exact ⟨v.up,v.push_up⟩

public lemma counit [EtLocalBC.{u}] [EtIntegralBC.{u}] (x : X)
    (A : CxSh.{_,u} (EtSite (Sp (X.residueField x)))) :
    ((map (eta x)).counitCx A).IsPull := by
  let g : Sp (X.residueField x) ⟶ _ := Spec.map (X.residue x)
  have : IsClosedImmersion g := .spec_of_surjective _ IsLocalRing.residue_surjective
  let sq : IsPullback (𝟙 _) g (eta x) (X.fromSpecStalk x) :=
    .of_horiz_isIso_mono ⟨Category.id_comp _⟩
  have := stalk_strict x
  have h := (EtLocalBC.push_bc sq A).arrow (.id _) map_id.symm CxSh.Arrow.isPull_id
  have k := (EtIntegralBC.counit_closed g A).comp h
  rw [CxSh.Arrow.counit_push, CxSh.Arrow.id_comp] at k
  exact k

open Function

namespace Coeff
variable {M : Type*} {N : Type*} [AddCommGroup M] [AddCommGroup N]

lemma prod (h : Coeff p M) (k : Coeff p N) : Coeff p (M × N) :=
  ⟨fun x => Prod.ext (h.1 x.1) (k.1 x.2), fun hp n hn => (h.2 hp n hn).prodMap (k.2 hp n hn)⟩

public lemma of_bij (h : Coeff p M) (e : N →+ M) (he : Bijective e) : Coeff p N := by
  refine ⟨fun x => he.1 (by rw [map_nsmul, map_zero, h.1]), fun hp n hn => ?_⟩
  apply (he.of_comp_iff' _).mp
  have : ⇑e ∘ (n • ·) = (n • ·) ∘ ⇑e := funext (map_nsmul e n)
  rw [this]
  exact (h.2 hp n hn).comp he

public lemma zero [Subsingleton M] : Coeff p M :=
  ⟨fun _ => Subsingleton.elim .., fun _ _ _ => bijective_of_subsingleton _⟩

lemma single (h : Coeff p M) (n i) : Coeff p ((Cx.single n M).E i) := by
  obtain rfl|ne := eq_or_ne i n
  · exact h.of_bij Cx.single.val ⟨fun _ _ => Cx.single.ext, fun x => ⟨Cx.single.mk _ x,rfl⟩⟩
  · have : Subsingleton ((Cx.single n M).E i) := Cx.single.subsingleton ne
    exact zero

public lemma nsmul_H (A : Cx) (n : ℕ) (i) :
    ⇑((n • Cx.Hom.id A).H i) = (n • ·) := by
  rw [← Cx.Hom.HAdd_apply]
  rw [map_nsmul, Cx.Hom.HAdd_apply, Cx.Hom.id_H]
  exact funext fun x => AddMonoidHom.smul_apply ..

lemma homology {A : Cx} (h : ∀ i, Coeff p (A.E i)) (i) : Coeff p (A.H i) := by
  have : p • Cx.Hom.id A = 0 := Cx.Hom.ext fun j => (h j).1
  refine ⟨fun x => ?_, fun hp n hn => ?_⟩
  · exact (congrFun ((nsmul_H A p i).symm.trans (by rw [this, Cx.Hom.zero_H])) x)
  · rw [← nsmul_H]
    exact Cx.Hom.qiso_of_bijective _ (fun j => (h j).2 hp n hn) i

end Coeff

lemma good_Rpush {S T : Site} (f : Geom S T) {A : CxSh S} (h : ∀ i, Good p (A.term i)) (i) :
    Good p ((f.Rpush A).term i) := by
  let F : A.Hom A →+ (f.Rpush A).Hom (f.Rpush A) :=
    ⟨⟨fun g => g.Rpush f, CxSh.Hom.Rpush_zero ..⟩, fun _ _ => CxSh.Hom.Rpush_add ..⟩
  have u : F (.id _) = .id _ := CxSh.Hom.Rpush_id ..
  have e (n : ℕ) : F (n • .id _) = n • .id _ := by rw [map_nsmul,u]
  have z : p • CxSh.Hom.id A = 0 :=
    CxSh.Hom.ext fun q => Cx.Hom.ext fun i => (h i q).1
  intro q
  refine ⟨fun x => ?_, fun hp n hn => ?_⟩
  · exact Cx.Hom.congr_f (congrArg (fun g => g.app q) ((e p).symm.trans
      (show _ = 0 from by rw [z,map_zero]))) x
  · change Bijective (((n • CxSh.Hom.id (f.Rpush A)).app q).f i)
    rw [← e]
    exact CxSh.Hom.Rpush_bijective _ (fun q i => (h i q).2 hp n hn) f q i

open CxSh

lemma diagonal {S : Site} {a b i : ℤ} {A : CxSh S}
    (ha : A.IsHGE a) (hb : A.IsHLE b)
    (h : ∀ j : ℤ, a ≤ j → j ≤ b → Subsingleton ((A.H j).H (i-j))) :
    Subsingleton (A.Rsections.H i) := by
  have step (j : ℤ) (hj : j ≤ b) : Subsingleton ((A.truncLE j).cx.Rsections.H i) := by
    induction hj' : (j+1-a).toNat generalizing j with
    | zero => exact cochains_H_zero _ _ _ fun q _ k _ => truncLE.acyclic_of_lt ha (by omega) q k
    | succ n ih =>
      have := ih (j-1) (by omega) (by omega)
      have := h j (by omega) hj
      have := ((A.H j).shiftEquiv (sub_add_cancel i j)).injective.subsingleton
      exact (Cx.inj_of_exact_zero ((truncLE.shortExact A j).rg.exact_mid i)
        (((truncGEKer.qiso_inclusion (sub_add_cancel j 1)).rg i).2.subsingleton)).subsingleton
  have := step b le_rfl
  exact ((truncLE.qiso_iff.mpr hb).rg i).2.subsingleton

@[expose] public section

def Supported (A : AbSh (EtSite X)) (Z : Set X) : Prop :=
  ∀ q : X.GeomPt, q.center ∉ Z → Subsingleton (A.stalk q)

def Vanishes (p : ℕ) (Z : Set X) (i : ℤ) : Prop :=
  ∀ A : AbSh.{_,1} (EtSite X), Good p A → Supported A Z → Subsingleton (A.H i)

/-- Induction step from vanishing for sheaves vanishing at a point.
For bounded cost (two degrees), reduce to sheaves not supported
at that point. Uses the fiber of the unit of derived pushforward. -/
theorem point_step [EtLocalBC.{1}] [EtIntegralBC.{1}] (hb : Base p X)
    {Z : Set X} (hZ : IsClosed Z) {x : X} (hx : x ∈ Z) {i : ℤ} (hi : 1 < i)
    (h : ∀ k ≥ i - 2, Vanishes p (Z \ {x}) k) : Vanishes p Z i := by
  intro A hA hAZ
  let f := map (eta x)
  let B := f.pullAb A
  have hB : Good p B := hA.pull f
  let R := f.Rpush (B.single 0)
  let t := f.Radjoint (sing f A) rfl
  let D := fiber t
  have hb' := hb.pull (eta x)
  have lb := AbSh.single.isGE B 0

  have edge : D.IsHGE 0 := by
    have d : D.IsGE 0 := (AbSh.single.isGE A 0).fiber (lb.Rpush f)
    intro q j hj
    have := d q j hj
    infer_instance
  have edge' : D.IsHLE 2 := by
    intro q j hj
    have : Subsingleton (((A.single 0).stalk q).E j) := Cx.single.subsingleton (by omega)
    exact (Cx.inj_of_exact_zero ((Cx.fiber.les (t.app q)).left (sub_add_cancel j 1))
      (amplitude _ hb' hB (by omega) q)).subsingleton

  have good (j) : Good p (D.H j) := by
    have m (k) : Good p (R.term k) :=
      good_Rpush f (fun a q => (hB q).single _ _) k
    exact fun q => Coeff.homology (A := D.stalk q)
      (fun k => ((hA q).single _ _).prod (m (k-1) q)) j

  have supp (j) : Supported (D.H j) (Z \ {x}) := by
    intro q hq
    by_cases e : q.center = x
    · obtain ⟨r,rfl⟩ := in_range q e
      have he : ((f.Rcounit (B.single 0)).comp t.arrow).Qiso := by
        erw [f.Rcounit_Radjoint]
        intro r
        exact ((B.single 0).augment_qiso ⟨_,lb⟩ r).comp
          (Cx.Hom.qiso_of_bijective _ (pull_sing f A r))
      exact Cx.fiber.acyclic_iff.mpr ((Cx.Hom.qiso_of_bijective
        ((f.Rcounit (B.single 0)).app r) (counit x _ r)).cancel_left (he r)) j
    · have hz : q.center ∉ Z := fun hz => hq ⟨hz,e⟩
      have := hAZ q hz
      have : Subsingleton ((R.stalk q).E (j-1)) := outside (eta x) _ hZ
        (fun y => by rw [eta, X.fromSpecResidueField_apply]; exact hx) hz (j-1)
      have : Subsingleton ((D.stalk q).E j) :=
        ⟨fun _ _ => Cx.fiber.ext (Cx.single.ext (Subsingleton.elim ..))
          (Subsingleton.elim (α := (R.stalk q).E _) ..)⟩
      exact inferInstanceAs (Subsingleton ((D.stalk q).H j))

  have hd : Subsingleton (D.Rsections.H i) :=
    diagonal edge edge' fun j _ hj => h _ (by omega) _ (good j) (supp j)
  have : Subsingleton ((B.single 0).Rsections.H i) := field hb' hB hi
  have : Subsingleton (R.Rsections.H i) := (f.leray_qiso ⟨_,lb⟩ i).2.subsingleton
  have : Subsingleton ((R.shift (-1)).Rsections.H (i+1)) :=
    ((Cx.shift.HEquiv R.Rsections (show (i+1) + -1 = i by omega)).injective.comp
      (Cx.Hom.qiso_of_bijective _ (R.rgShift_bijective (-1)) _).1).subsingleton
  exact (Cx.inj_of_exact_zero ((fiber.shortExact t).rg.exact_right rfl) hd).subsingleton

end

end OAI.NumberTheory.Transcendence.Deep.CD
