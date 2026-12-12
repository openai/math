module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.EResidue
public import OAI.NumberTheory.Transcendence.Modularity.LLC.ELines
public import OAI.NumberTheory.Transcendence.Deep.Et.SchPairLES
import OAI.NumberTheory.Transcendence.Deep.Et.SchPairDescent
import OAI.NumberTheory.Transcendence.Modularity.LLC.BPrime


@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Residue

open AtTrait Arith Arith.Local OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber OLGeo

variable (q : Nat.Primes) (m : Lvl)

abbrev wholeVol := xmap (UR q) (volume m)

def param : Γ(whole q m, ⊤) :=
  (wholeVol q m).appTop.hom (Vol.unif q m (UR q))


lemma basic : ((whole q m).basicOpen (param q m) : Set _) = Set.range (j q (X m)) := by
  rw [j, range_base_generic q]
  refine Set.ext fun x => ((whole q m).mem_basicOpen (U := ⊤) _ x trivial).trans ?_
  change IsUnit ((whole q m).germOs ⊤ x trivial (param q m)) ↔
    ¬ snd _ _ x = _
  rw [param, Vol.unif, Vol.map_param, Vol.map_param, Vol.isUnit_param,
    ← mem_prime_iff_closedPoint q]
  have e := Sp.support_asIdeal ((snd _ _).pt ((whole q m).ptOs x))
  rw [Scheme.pt.support_pt] at e
  simp only [Scheme.pt.support_ptOs] at e
  rw [e, Ideal.mem_comap, map_natCast]
  exact (IsLocalRing.notMem_maximalIdeal ..).symm

variable {q m}

lemma associated {l : Lvl} {g} (hg : Dom m l g) (hd : m.depth q = l.depth q) :
    Associated ((xmap (UR q) (move hg)).appTop (param q m)) (param q l) := by
  let f := xmap (UR q) (Vol.power hg.le (angle m g))
  have he : xmap (UR q) (move hg) ≫ wholeVol q m = wholeVol q l ≫ f := by
    unfold f wholeVol
    rw [← xmap_comp, ← xmap_comp, move_volume]
  have h := congrArg Scheme.Hom.appTop he
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h
  refine (Associated.of_eq (ConcreteCategory.congr_hom h (Vol.unif q m (UR q)))).trans ?_
  exact (Vol.unif_smul q (RingHom.id (UR q)) hg.le _ hd).map (wholeVol q l).appTop.hom


variable (hm : Safe q m) [Strata]

def chart : Chart q (X m) where
  regular := regular_whole hm
  t := param q m
  basic := basic q m
  O := O q m
  dense := dense_ordinary q m
  prime x hx := by
    rw [Scheme.pt.evalΓ_ptOs]
    exact prime_whole hm hx

variable [Model]
include hm

lemma sectionExists :
    ∃ s, s ≫ wholeVol q m = 𝟙 _ ∧ ∀ y, s y ∉ wholeSS q m := by
  let U : (whole q m).Opens := ⟨_, (isClosed_wholeSS q m).isOpen_compl⟩
  let f := U.ι ≫ wholeVol q m
  have : Smooth f := Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun x =>
    (U.ι.smoothAt x).comp (smooth_whole hm (.inr x.2))
  have : IsTuft (Whole q (Sp (Cyclo m))) := IsTuft.of_integral (snd ..)
    (isStrictCenter_closedPoint _)
  suffices ∃ s, s ≫ f = 𝟙 _ by
    obtain ⟨s,hs⟩ := this
    exact ⟨s ≫ U.ι, (Category.assoc ..).trans hs, fun y => (s y).2⟩
  refine IsTuft.smooth_section f (fun y hy => ?_)
  change IsClosed {y} at hy
  have : y ∈ Set.range (i q _) := by
    rw [i, range_base_closed]
    have : IsClosed {snd _ _ y} := Set.image_singleton .. ▸ (snd _ _).isClosedMap _ hy
    exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp this))
  obtain ⟨a,rfl⟩ := this
  obtain ⟨ε,rfl⟩ := Vol.ofVol_surjective a
  obtain ⟨x,rfl,hx⟩ := exists_ordinary ε
  have e : wholeVol q m (wholePt x) = i q _ (vol x).ofVol := by
    rw [wholePt, ← Scheme.Hom.comp_apply, ← xmap_base, Scheme.Hom.comp_apply,
      volume_eq, geoVol_ofPt]
  have u : wholePt x ∈ U := by
    change ofPt x ∉ spInc q m ⁻¹' wholeSS q m
    rw [preimage_wholeSS]
    exact (ofPt_mem_ordinary _).mpr hx



  rw [wholePt_eq] at u e
  let z := point x (algebraMap (UR q) (kBar q))
  let t := z.restrict U u
  have ht : t.hom ≫ f = z.hom ≫ wholeVol q m := by
    unfold f
    rw [← Category.assoc, show t.hom ≫ U.ι = z.hom from
      congrArg Scheme.pt.hom (by show U.ι.pt t = z; simp [t])]
  refine ⟨_, t.hom, ?_⟩
  rw [ht]
  refine ⟨?_, ⟨IsLocalRing.closedPoint _, e⟩⟩
  have : IsClosedImmersion ((z.hom ≫ wholeVol q m) ≫ snd _ _) := by
    have e : z.hom ≫ snd _ _ = Sp.map _ := congrArg Scheme.pt.hom (snd_point ..)
    simp only [Category.assoc, wholeVol, xmap, map_snd, Sp.map_id, Category.comp_id, e]
    infer_instance
  exact IsClosedImmersion.of_comp _ (snd _ _)

def spl : Split q (X m) where
  D := Sp (Cyclo m)
  v := volume m
  connected := gc_volume m
  s := (sectionExists hm).choose
  sv := (sectionExists hm).choose_spec.1


lemma fits : (chart hm).Fits (spl hm) where
  parameter := by
    have e : (xmap _ (spl hm).v ≫ (spl hm).s) ≫ xmap _ (spl hm).v = xmap _ (spl hm).v := by
      rw [Category.assoc, (spl hm).sv, Category.comp_id]
    have h := congrArg Scheme.Hom.appTop e
    rw [Scheme.Hom.comp_appTop] at h
    exact ConcreteCategory.congr_hom h (Vol.unif q m (UR q))
  ord y := by
    change _ ∉ ss q m
    rw [← preimage_wholeSS, Set.mem_preimage, ← Scheme.Hom.comp_apply,
      Split.sec_base]
    exact (sectionExists hm).choose_spec.2 _

end OAI.NumberTheory.Transcendence.Modularity.LLC.Residue

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Residue

open AtTrait Arith Arith.Local OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber OLGeo

variable (q : Nat.Primes) (n : ℕ) (m : Lvl)

abbrev G := V n (Geo q (X m))
abbrev SpH := V n (special q m)
abbrev EtaH := V n (Eta q (X m))

variable {q m n} {l : Lvl} {g : GLAd}

abbrev mv (hg : Dom m l g) : G q n m →ₗ[ZMod n] G q n l :=
  pull n (xmap _ (move hg))

abbrev ηmv (hg : Dom m l g) : EtaH q n m →ₗ[ZMod n] EtaH q n l :=
  pull n (xmap _ (move hg))

abbrev geo : EtaH q n m →ₗ[ZMod n] G q n m :=
  pull n (k q (X m))

lemma geo_mv (hg : Dom m l g) (a : EtaH q n m) :
    geo (ηmv hg a) = mv hg (geo a) := by
  unfold geo ηmv mv
  rw [← pull_comp, ← xmap_base, pull_comp]


abbrev domK (m : Lvl) (a : GLq.K q) := Dom.single_K m a.property

def IWfix (x : G q n m) : Prop :=
  ∀ a ∈ IW q, mv (domK m a) x = x

lemma IWfix.sub {x y : G q n m} (hx : IWfix x) (hy : IWfix y) :
    IWfix (x - y) :=
  fun a ha => by rw [map_sub, hx a ha, hy a ha]

lemma IWfix.away {x : G q n m} (hx : IWfix x) (hg : Dom m l g) (hone : g q = 1) :
    IWfix (mv hg x) := by
  intro a ha
  suffices mv (domK l a) (mv hg x) = mv hg (mv (domK m a) x) by rw [this, hx a ha]
  simp only [mv, ← pull_comp, ← xmap_comp]
  rw [move_comp, move_comp, move_congr (hh := hg.mul (domK m a))]
  ext p : 1
  by_cases e : p = q
  · subst p; simp [hone]
  · simp [GLAd.single,e]

abbrev omv (hg : Dom m l g) (x : O q l) : O q m :=
  ⟨specialMove q hg x, (specialMove_mem_ordinary ..).mpr x.2⟩

variable (hm : Safe q m) [Strata]

include hm in
lemma first_away (hg : Dom m l g) (hone : g q = 1) (hd : m.depth q = l.depth q)
    (x : O q l) :
    (omv hg x).val ∈ T q m ↔ x.val ∈ T q l := by
  rw [T,T, Set.mem_ofPred_eq, Set.mem_ofPred_eq, and_iff_right x.2, and_iff_right (omv hg x).2]
  change label (specialMove q hg x) = _ ↔ _
  rw [label_move_of_one hm hg hone]
  have aux {d e} (h : d = e) (t : OL q e) : OL.reduce h.le t = 1 ↔ t = 1 := by
    subst d; simp
  exact aux hd _


variable [EtLocalBC.{0}]

def res (z : Root q n) : EtaH q n m →+ LC q m (ZMod n) where
  toFun a := ⟨(chart hm).res z a, (chart hm).val_lc z a⟩
  map_zero' := LocallyConstant.ext (congrFun (map_zero ((chart hm).res z)))
  map_add' a b := LocallyConstant.ext (congrFun (map_add ((chart hm).res z) a b))

lemma res_mv (z : Root q n) (hg : Dom m l g) (hd : m.depth q = l.depth q)
    (a : EtaH q n m) (x : O q l) :
    res (hm.mono hg.le) z (ηmv hg a) x = res hm z a (omv hg x) :=
  (chart _).res_xmap z (chart hm) (move hg) (associated hg hd) x (omv hg x).2 a

lemma res_act (z : Root q n) (k : GLq.K q) (a : EtaH q n m) :
    res hm z (ηmv (domK m k) a) = (lines _ hm).act k (res hm z a) :=
  LocallyConstant.ext (res_mv hm z (domK m k) rfl a)

variable [NeZero n] [EtProperBaseChange.{0}]

abbrev sp : SpH q n m →ₗ[ZMod n] G q n m :=
  spec q n (X m)


omit [EtLocalBC] [Strata] in
lemma sp_mv (hg : Dom m l g) (x : SpH q n m) :
    sp (pull n (specialMove q hg) x) = mv hg (sp x) :=
  spec_xmap _ x

variable [Model]
include hm

lemma sp_inj : Function.Injective (sp (q := q) (m := m) (n := n)) :=
  (spl hm).injective_spec (regular_whole hm)

lemma mem_sp (z : Root q n) (a : EtaH q n m) :
    geo a ∈ sp.range ↔ res hm z a ∈ Set.range volLC := by
  rw [volume_only]
  refine ((chart hm).mem_spec z (spl hm) (fits hm) a).trans ?_
  refine forall₂_congr fun x y => imp_congr ?_ Iff.rfl
  change xmap _ (volume m) _ = xmap _ (volume m) _ ↔ _
  rw [volume_eq, volume_eq, Vol.ofVol_injective.eq_iff]

lemma res_fixed (z : Root q n) {a : EtaH q n m}
    (ha : geo a ∈ sp.range) (k) :
    (lines _ hm).act k (res hm z a) = res hm z a := by
  obtain ⟨u,e⟩ := (mem_sp hm z a).mp ha
  rw [← e, invariant]


lemma trial_spec (hn : ¬ q.val ∣ n)
    (N : ℕ) (x : G q n m) (hx : Inert x)
    (ht : ∀ g, ∑ i ∈ Finset.range N, mv (domK m (up q ^ i * g)) x ∈ sp.range) :
    (Lines.mass q (m.depth q) * N) • x ∈ sp.range := by
  obtain ⟨a,rfl⟩ := (spl hm).lift_k hx
  obtain ⟨z⟩ := root_exists hn
  change _ • geo a ∈ _
  rw [← map_nsmul, mem_sp hm z, map_nsmul]
  let b (g) := ∑ i ∈ Finset.range N, ηmv (domK m (up q ^ i * g)) a
  have hb (g) : geo (b g) ∈ sp.range := by simpa only [b, map_sum, geo_mv] using ht g
  have e (g) : (lines _ hm).trial N (res hm z a) g = res hm z (b g) := by
    simp only [Lines.trial, b, map_sum, res_act]
  rw [(lines _ hm).trial_fixed N (res hm z a)
    (fun g k => by rw [e]; exact res_fixed hm z (hb g) k), e]
  obtain ⟨u,h⟩ := (mem_sp hm z (b 1)).mp (hb 1)
  exact ⟨_ • u, by rw [map_nsmul,h]⟩


variable [Moves] (hd : m.depth q = 1)
include hd

lemma piecewise (z : Root q n) (a : EtaH q n m) (ha : IWfix (geo a))
    {x y : O q m} (e : geoVol x.val = geoVol y.val)
    (s : x.val ∈ T q m ↔ y.val ∈ T q m) :
    res hm z a x = res hm z a y := by
  refine lc_piecewise hm hd _ (fun g hg => ?_) e s
  rw [← res_act, ← map_sub, ← mem_sp, map_sub, geo_mv, ha g hg, sub_self]
  exact zero_mem _

lemma variation_sp (hn : ¬ q.val ∣ n) (x : G q n m) (hx : Inert x) (hi : IWfix x)
    (hg : Dom m l g) (hd' : m.depth q = l.depth q) (he : g q = 1) (ha : angle m g = 1) :
    mv hg x - mv (.one hg.le) x ∈ sp.range := by
  obtain ⟨z⟩ := root_exists hn
  obtain ⟨a,rfl⟩ := (spl hm).lift_k hx
  change mv hg (geo a) - mv _ (geo a) ∈ _
  rw [← geo_mv, ← geo_mv, ← map_sub, mem_sp (hm.mono hg.le) z, map_sub]
  suffices res (hm.mono hg.le) z (ηmv hg a) = res _ z (ηmv (.one hg.le) a) by
    exact ⟨0, by rw [this, sub_self,map_zero]⟩
  ext y
  rw [res_mv hm z hg hd', res_mv hm z _ hd']
  refine piecewise hm hd z a hi ?_ ?_
  · simp [specialMove, geoVol_move, ha]
  · rw [first_away hm hg he hd', first_away hm _ rfl hd']


lemma reflects_sp (hn : ¬ q.val ∣ n) (x : G q n m) (hx : Inert x) (hi : IWfix x)
    (h : m ≤ l) (hl : l.depth q = 1)
    (hs : mv (.one h) x ∈ sp.range) :
    x ∈ sp.range := by
  obtain ⟨z⟩ := root_exists hn
  obtain ⟨a,rfl⟩ := (spl hm).lift_k hx
  obtain ⟨u,e⟩ := (mem_sp (hm.mono h) z (ηmv (.one h) a)).mp (by rw [geo_mv]; exact hs)
  apply (mem_sp hm z a).mpr
  rw [volume_only]
  have r (ε : Vol l (kBar q)) (t : O q m) (ht : ε.reduce h = geoVol t.val) :
      u ε = res hm z a t := by
    obtain ⟨b,eb,hb⟩ := both (hm.mono h) hl ε (t.val ∈ T q m)
    rw [← eb, ← volLC_apply u b, e, res_mv hm z _ (hd.trans hl.symm)]
    apply piecewise hm hd z a hi
    · simp [specialMove, geoVol_move, eb, ht]
    · rw [first_away hm _ rfl (hd.trans hl.symm)]
      exact hb
  intro y z hy
  obtain ⟨ε,he⟩ := Vol.reduce_surjective h (geoVol y.val)
  exact (r ε y he).symm.trans (r ε z (he.trans hy))

end OAI.NumberTheory.Transcendence.Modularity.LLC.Residue


/-! ## Relative cohomology as lines -/

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Residue

open AtTrait Arith Arith.Local OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber OLGeo
open Et.SchPair

variable (q : Nat.Primes) (n : ℕ) (m : Lvl)

abbrev pair : Et.SchPair := ⟨special q m, ss q m, isClosed_ss ..⟩

abbrev Rel := (pair q m).H (ZMod n) 1

variable {q n m} {l : Lvl} {g : GLAd}

abbrev pmv (q) (hg : Dom m l g) : (pair q l).Hom (pair q m) :=
  ⟨specialMove q hg, fun _ => (specialMove_mem_ss ..).mpr⟩

abbrev pgal (m) (σ : GQp q) : (pair q m).Hom (pair q m) :=
  ⟨gal _ _ σ, (gal_preimage_ss m σ).symm.subset⟩

abbrev rmv (hg : Dom m l g) : Rel q n m →ₗ[ZMod n] Rel q n l :=
  (pmv q hg).pull _ _

abbrev rgal (σ : GQp q) : Rel q n m →ₗ[ZMod n] Rel q n m :=
  (pgal m σ).pull _ _


abbrev OLm (q) (m : Lvl) := OL q (m.depth q)

def piece (a : OLm q m) : (pair q m).Cut where
  set := {x | x ∈ O q m ∧ label x = a}
  subset' := fun _ hx => hx.1
  isOpen' := by
    convert (isOpen_ordinary q m).isOpenMap_subtype_val _ (label_locallyConstant q m {a}) using 1
    ext x
    simp
    exact and_comm
  isOpen_compl' := by
    convert (isOpen_ordinary q m).isOpenMap_subtype_val _ (label_locallyConstant q m {a}ᶜ) using 1
    ext x
    simp [pair, Et.SchPair.interior, O, ordinary]
    tauto

abbrev part (a : OLm q m) : Rel q n m →ₗ[ZMod n] Rel q n m :=
  (pair q m).cut _ (piece a) 1

abbrev plus : Rel q n m →ₗ[ZMod n] Rel q n m := part 1

abbrev rotR (g : GLq.K q) : Rel q n m →ₗ[ZMod n] Rel q n m :=
  rmv (domK m g)

lemma rotR_mul (g h) (x : Rel q n m) :
    rotR (g*h) x = rotR g (rotR h x) := by
  have e : pmv q (domK m (g*h)) = (pmv q (domK m g)).trans (pmv q (domK m h)) :=
    Hom.ext (rot_mul ..)
  rw [rotR,rmv,e,Hom.pull_trans]
  rfl

lemma rotR_one (x : Rel q n m) : rotR 1 x = x := by
  have e : pmv q (domK m 1) = (pair q m).id := Hom.ext (rot_one ..)
  rw [rotR,rmv,e,Hom.pull_id]
  rfl


lemma detect_parts (x : Rel q n m) (h : ∀ a, part a x = 0) : x = 0 := by
  let := Fintype.ofFinite (OLm q m)
  exact ((pair q m).sum_cut _ piece
    (fun y hy => ⟨label y, ⟨hy,rfl⟩, fun _ h => h.2.symm⟩) 1 x).symm.trans
    (Finset.sum_eq_zero (fun a _ => h a))

instance finMv (hg : Dom m l g) : IsFinite (pmv q hg).map := by
  change IsFinite (specialMove q hg)
  infer_instance

section

variable (hm : Safe q m) [Strata]

lemma plus_gal (σ : GQp q) (x : Rel q n m) :
    plus (rgal σ x) = rgal σ (plus x) := by
  apply cut_pull
  intro y hy
  have hy' : y ∈ O q m := (gal_preimage_ordinary m σ).subset hy
  change _ ∧ _ ↔ _ ∧ label (gal _ _ σ y) = _
  change _ ∈ O q m at hy
  rw [and_iff_right hy', and_iff_right hy, label_gal]

include hm

lemma plus_rmv (hg : Dom m l g) (he : g q = 1) (hd : m.depth q = l.depth q)
    (x : Rel q n m) :
    plus (rmv hg x) = rmv hg (plus x) :=
  cut_pull _ (pmv q hg) _ _ (fun y hy => (first_away hm hg he hd
    ⟨y,(specialMove_mem_ordinary ..).mp hy⟩).symm) _ _


lemma rotate_plus (k : GLq.K q) (x : Rel q n m) :
    plus (rotR k x) = rotR k (part (k⁻¹ • 1) x) := by
  apply cut_pull
  intro y hy
  change specialMove q _ _ ∈ O q m at hy
  have hy' : y ∈ O q m := (specialMove_mem_ordinary ..).mp hy
  change _ ∧ _ ↔ specialMove q _ _ ∈ _ ∧ label (specialMove q _ _) = _
  rw [and_iff_right hy', and_iff_right hy, label_move_K hm k hy', smul_left_cancel_iff]

variable (n) [EtIntegralBC.{0}]

def relLines : Lines q (m.depth q) (Rel q n m) where
  act k := (rotR k).toAddMonoidHom
  one := rotR_one
  mul := rotR_mul
  first := plus.toAddMonoidHom
  k1 {k} hk x := by
    have he : (pmv q (domK m k)).map ≫ snd _ _ = (pair q m).id.map ≫ snd _ _ := by
      simp [specialMove,xmap]
    have h := cut_pull_congr (ZMod n) _ _ _ he (piece 1)
      (fun _ hy _ => fixed_k1 hm hk hy) 1 x
    rw [Hom.pull_id] at h
    exact h
  detect {x} h := by
    refine detect_parts x (fun a => ?_)
    obtain ⟨k,rfl⟩ := MulAction.exists_smul_eq (GLq.K q) 1 a
    have e : plus (rotR k⁻¹ x) = 0 := h _
    rw [rotate_plus hm, inv_inv] at e
    apply_fun rotR k at e
    rwa [← rotR_mul, mul_inv_cancel, rotR_one, map_zero] at e

end


/-! The low-degree exact sequence. -/

abbrev send : SS q m ≃ (pair q m).boundary :=
  Equiv.ofInjective SS.sp SS.sp_injective

lemma closed (x : (pair q m).boundary) : IsClosed {x} := by
  obtain ⟨x,rfl⟩ := send.surjective x
  exact preimage_closedPoints_subset Subtype.val_injective continuous_subtype_val x.isClosed_sp

lemma discrete : DiscreteTopology (pair q m).boundary := by
  have : T1Space (pair q m).boundary := ⟨closed⟩
  have : Finite (pair q m).boundary := finite_ss ..
  infer_instance

def put : (SS q m → ZMod n) →ₗ[ZMod n] LocallyConstant (pair q m).boundary (ZMod n) where
  toFun f := ⟨f ∘ send.symm, fun _ => by have := discrete (q := q) (m := m); exact isOpen_discrete _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma put_apply (f : SS q m → ZMod n) (x) : put f (send x) = f x :=
  congrArg f (send.symm_apply_apply _)

lemma lc_ext {f g : LocallyConstant (pair q m).boundary (ZMod n)}
    (h : ∀ x, f (send x) = g (send x)) : f = g :=
  LocallyConstant.ext (send.surjective.forall.mpr h)

lemma put_surj :
    Function.Surjective (put (q := q) (m := m) (n := n)) :=
  fun f => ⟨f ∘ send, lc_ext (fun _ => put_apply ..)⟩

abbrev down : Rel q n m →ₗ[ZMod n] SpH q n m :=
  (pair q m).π _ _


variable {n' : ℕ}

abbrev rpost (φ : ZMod n →+ ZMod n') : Rel q n m →+ Rel q n' m :=
  (pair q m).post φ _

lemma down_rmv (hg : Dom m l g) (x : Rel q n m) :
    down (rmv hg x) = pull n (specialMove q hg) (down x) :=
  Hom.π_pull _ (pmv q hg) _ _

lemma down_rgal (σ : GQp q) (x : Rel q n m) :
    down (rgal σ x) = pull n (gal _ _ σ) (down x) :=
  Hom.π_pull _ (pgal m σ) _ _

lemma down_rpost (φ : ZMod n →+ ZMod n') (x : Rel q n m) :
    down (rpost φ x) = AtTrait.post φ (down x) :=
  π_post _ _ _ _

lemma rpost_plus (φ : ZMod n →+ ZMod n') (x : Rel q n m) :
    rpost φ (plus x) = plus (rpost φ x) :=
  post_cut _ _ _ _ _

lemma rpost_rmv (φ : ZMod n →+ ZMod n') (hg : Dom m l g) (x : Rel q n m) :
    rpost φ (rmv hg x) = rmv hg (rpost φ x) :=
  Hom.post_pull ..

variable [EtIntegralBC.{0}]

abbrev bd : (SS q m → ZMod n) →ₗ[ZMod n] Rel q n m :=
  (pair q m).δ _ ∘ₗ put

lemma down_surj : Function.Surjective (down (q := q) (n := n) (m := m)) :=
  π_surjective _ (snd _ _) _ (finite_ss ..) one_ne_zero


lemma down_zero (x : Rel q n m) : down x = 0 ↔ ∃ f, bd f = x :=
  ((pair q m).exact_δ_π _ x).trans put_surj.exists

lemma down_bd (f : SS q m → ZMod n) : down (bd f) = 0 :=
  (down_zero _).mpr ⟨_,rfl⟩

lemma rmv_bd (hg : Dom m l g) (f : SS q m → ZMod n) :
    rmv hg (bd f) = bd (fun x => f (x.move hg)) := by
  refine (Hom.pull_δ _ _ _).trans (congrArg _ (lc_ext (fun x => ?_)))
  have e : (pmv q hg).boundMap (send x) = send (x.move hg) :=
    Subtype.ext (x.sp_move hg).symm
  change put f _ = _
  rw [put_apply,e,put_apply]

lemma rgal_bd (σ : GQp q) (f : SS q m → ZMod n) :
    rgal σ (bd f) = bd (fun x => f (x.gal σ)) := by
  refine (Hom.pull_δ _ _ _).trans (congrArg _ (lc_ext (fun x => ?_)))
  have e : (pgal m σ).boundMap (send x) = send (x.gal σ) :=
    Subtype.ext (x.sp_gal σ).symm
  change put f _ = _
  rw [put_apply,e,put_apply]

lemma rpost_bd (φ : ZMod n →+ ZMod n') (f : SS q m → ZMod n) :
    rpost φ (bd f) = bd (fun x => φ (f x)) := by
  refine (post_δ _ _ _).trans (congrArg _ (lc_ext (fun x => ?_)))
  change φ (put f _) = _
  rw [put_apply, put_apply]


section
omit [EtIntegralBC]

variable [Strata]

lemma same_vol (f : LocallyConstant (special q m) (ZMod n))
    {x y} (he : geoVol x = geoVol y) : f x = f y :=
  f.isLocallyConstant.apply_eq_of_isPreconnected
    (isConnected_geoVol _).isPreconnected he rfl

end

variable [Strata]

lemma bd_volume {f : SS q m → ZMod n} (hf : bd f = 0) (x y)
    (h : vol x.pt = vol y.pt) : f x = f y := by
  obtain ⟨z,hz⟩ := ((pair q m).δ_eq_zero _ (put f)).mp hf
  rw [← put_apply f x, ← put_apply f y, ← hz, ← hz]
  exact same_vol z ((geoVol_ofPt x.pt).trans (h.trans (geoVol_ofPt y.pt).symm))

lemma h_zero_void : Subsingleton ((pair q m).H (ZMod n) 0) := by
  refine (pair q m).h_zero_void _ (fun f h => LocallyConstant.ext (fun y => ?_))
  obtain ⟨x,hx⟩ := exists_SS (geoVol y)
  exact (same_vol f ((geoVol_ofPt x.pt).trans hx).symm).trans (h (send x))

variable (hm : Safe q m)

include hm in
lemma rot_bd (k : GLq.K q) (f : SS q m → ZMod n) :
    rotR k (bd f) = bd f := by
  unfold rotR
  rw [rmv_bd]
  exact congrArg _ (funext fun x => congrArg f (ss_K hm k.property x))


abbrev raise : Rel q n hm.away →ₗ[ZMod n] Rel q n m :=
  rmv (.one hm.away_le)

omit [EtIntegralBC] [Strata] in
lemma rot_raise (k : GLq.K q) (x : Rel q n hm.away) :
    rotR k (raise hm x) = raise hm x := by
  have e : (pmv q (domK m k)).trans (pmv q (.one hm.away_le)) = pmv q (.one hm.away_le) :=
    Hom.ext (drop_rot hm k)
  unfold rotR raise rmv
  rw [← LinearMap.comp_apply, ← Hom.pull_trans,e]

variable [Moves]

lemma bd_low (f : SS q m → ZMod n) :
    ∃ t, raise hm (bd t) = bd f := by
  let e := Equiv.ofBijective _ (SS.bijective_away hm)
  exact ⟨f ∘ e.symm, (rmv_bd _ _).trans
    (congrArg bd (funext fun x => congrArg f (e.symm_apply_apply x)))⟩

variable (n)

theorem relDouble (hd : m.depth q = 1) :
    (relLines n hm).Double (raise hm).toAddMonoidHom := by
  obtain ⟨mono,eq⟩ := cyclic (ZMod n) (snd (X hm.away) (kBar q))
    (pmv q (.one hm.away_le)) (piece 1) (pmv q (domK m (spinner q)))
    (drop_rot ..) _ spinPeriod_pos (specialMove_preimage_ss ..)
    (fun _ hc hz => cycle_spinner hm hd hz hc) h_zero_void


  have comm (g) (hg : g ∈ IW q) (x : Rel q n m) :
      plus (rotR g x) = rotR g (plus x) :=
    cut_pull _ _ _ _ (fun _ _ => (rot_mem_iff hm hd hg).symm) 1 x
  have idx (x : Rel q n m) : plus (plus x) = plus x := cut_cut ..
  refine ⟨hd,rot_raise hm, mono,comm,idx,fun x => ?_, fun x h => (eq _).mp ?_⟩
  · exact Hom.cut_pull_cut_disjoint _ _ _ _
      (fun _ hx => mt (rot_mem hm hd hx _).mp wK_not_mem) 1 x
  · change plus (rotR _ (plus x)) = plus x
    rw [← comm _ (spinner_mem q),idx]
    exact h

end OAI.NumberTheory.Transcendence.Modularity.LLC.Residue


namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Residue

open AtTrait

variable {q : Nat.Primes} {n : ℕ} {m : Lvl}
variable [EtIntegralBC.{0}] [Strata]
variable [EtProperBaseChange.{0}] [NeZero n]

abbrev proj : Rel q n m →ₗ[ZMod n] G q n m := sp ∘ₗ down

omit [EtIntegralBC] [Strata] in
lemma proj_rmv {l g} (hg : Dom m l g) (x : Rel q n m) :
    proj (rmv hg x) = mv hg (proj x) := by
  simp only [proj, LinearMap.comp_apply]
  rw [down_rmv, sp_mv]

omit [Strata] in
lemma proj_bd (f : SS q m → ZMod n) :
    proj (bd f) = 0 := by
  rw [proj, LinearMap.comp_apply]
  rw [down_bd, map_zero]

variable [Model] [EtLocalBC.{0}] (hm : Safe q m)
include hm

lemma proj_zero (x : Rel q n m) (hx : proj x = 0) :
    ∃ f, bd f = x :=
  (down_zero x).mp (sp_inj hm (hx.trans (map_zero _).symm))

omit hm in
def charge (q : Nat.Primes) (m : Lvl) (N : ℕ) :=
  (Lines.mass q (m.depth q) * N)^2

omit hm [Strata] [Model] [EtLocalBC] [EtProperBaseChange] [EtIntegralBC] in
lemma charge_pos {N} (hp : 0 < N) : 0 < charge q m N :=
  pow_pos (mul_pos Lines.mass_pos hp) _


/-- Integral test for supercuspidal vectors, via specialization. -/
theorem trial_kill (hn : ¬ q.val ∣ n)
    (N : ℕ) (x : G q n m) (hx : Inert x)
    (ht : ∀ g, ∑ i ∈ Finset.range N, mv (domK m (up q ^ i * g)) x = 0) :
    charge q m N • x = 0 := by
  obtain ⟨a,ha⟩ := trial_spec hm hn N x hx (fun g => by rw [ht]; exact zero_mem _)
  obtain ⟨y,rfl⟩ := down_surj a
  change proj y = _ at ha
  let L := relLines n hm
  have t0 (g) : proj (L.trial N y g) = 0 := by
    change proj (∑ i ∈ Finset.range N, rmv (domK m (up q ^ i * g)) y) = 0
    simp only [map_sum, proj_rmv, ha, map_nsmul, ← Finset.smul_sum, ht, smul_zero]
  have fixed (g k) : L.act k (L.trial N y g) = L.trial N y g := by
    obtain ⟨f,hf⟩ := proj_zero hm _ (t0 g)
    rw [← hf]
    exact rot_bd hm k f
  rw [charge, sq, mul_smul, ← ha, ← map_nsmul, L.trial_fixed N y fixed,
      map_nsmul, t0, smul_zero]

end OAI.NumberTheory.Transcendence.Modularity.LLC.Residue
