module

import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.Sheaf
public import OAI.NumberTheory.Transcendence.Deep.ATower.Pi

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Hyperplane
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.BettiTrace
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleChern
public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleHirsch
import OAI.NumberTheory.Transcendence.Deep.Artin.Cross
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.SmoothSpec
import OAI.NumberTheory.Transcendence.Deep.Primitive.ValEt
import OAI.NumberTheory.Transcendence.Deep.RZ.Place
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Projective bundle formula, finite coefficients

First on projective space over an alg. closed field: use a place from ℂ,
smooth and proper base change, and Artin comparison carrying c₁ to
the Betti class. Then general families via Leray–Hirsch.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EtaleProjective

open CycleClass

section

variable {k k' R R' : Type} [CommRing k] [CommRing k'] [CommRing R] [CommRing R']
    {H : Coh k R} {H' : Coh k' R'} {X Y : SchFT k} {X' Y' : SchFT k'}
    {F : ∀ i, H.g X i →+ H'.g X' i}
    {G : ∀ i, H.g Y i →+ H'.g Y' i}

lemma map_pbf {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (hF : Coh.Maps F)
    (hp : ∀ i x, F i (H.pull p i x) = H'.pull p' i (G i x))
    (r : ℕ) (c : H.g X 2) (i : ℤ) (a) :
    F i (H.pbfMap p r c i a) = H'.pbfMap p' r (F 2 c) i (fun j => G _ (a j)) := by
  simp only [Coh.pbfMap_apply, map_sum, hF.cup, hF.pow, hp]

lemma transfer {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (hF : Coh.Maps F)
    (hp : ∀ i x, F i (H.pull p i x) = H'.pull p' i (G i x))
    (f : ∀ i, Bijective (F i)) (g : ∀ i, Bijective (G i))
    {r : ℕ} {c : H.g X 2} {c' : H'.g X' 2} (e : F 2 c = c') (i : ℤ) :
    Bijective (H.pbfMap p r c i) ↔ Bijective (H'.pbfMap p' r c' i) := by
  subst e
  rw [← (f i).of_comp_iff']
  convert (Bijective.piMap (fun j : Fin r => g (i - 2*j.val))).of_comp_iff _ using 1
  apply iff_of_eq
  exact congrArg Bijective (funext (map_pbf hF hp r c i))

lemma pbf_smul (p : X ⟶ Y) {r : ℕ} (c : H.g X 2) {u : R} (hu : IsUnit u) (i : ℤ) :
    Bijective (H.pbfMap p r (u • c) i) ↔ Bijective (H.pbfMap p r c i) := by
  convert (Bijective.piMap (fun j : Fin r => (hu.pow j.val).smul_bijective
      (β := H.g Y (i - 2*j.val)))).of_comp_iff _ using 1
  apply iff_of_eq
  apply congrArg Bijective
  funext a
  simp only [Function.comp_apply, Coh.pbfMap_apply, Pi.map_apply, Coh.pow, CupOp.powMul_smul,
    map_smul, LinearMap.smul_apply]

end

/-! ### The standard projective space -/

variable {n : ℕ}

def PB {k : Type} [CommRing k] (z : KummerRoot n k) (r : ℕ) : Prop :=
  ∀ i, Bijective ((etale k (ZMod n)).pbfMap (P k (Fin r)).toBase r
    (etale.c1 z _ (O1 k _)) i)

section

variable [EtaleAnFacts] [Betti.AnRegular] [ZigComparison] [ArtinComparison]
  [betti.BundleFormula]

lemma complex (z : KummerRoot n ℂ) (r : ℕ) : PB z r := by
  have := z.neZero
  let z' := KummerRoot.ofField (Complex.isPrimitiveRoot_exp n (NeZero.ne n))
    (by exact_mod_cast NeZero.ne n)
  obtain ⟨u,rfl⟩ := z'.exists_twist z
  intro i
  rw [etale.c1_twist, pbf_smul _ _ (u⁻¹).isUnit]
  let s := RingHom.id ℂ
  let X := P ℂ (Fin r)
  let e (Y : SchFT ℂ) (i) : (etale ℂ (ZMod n)).g Y i →+ (betti s (ZMod n)).g Y i :=
    Arch.EB Y.π (Sp.pt s) (ZMod n) i
  have ebij (Y : SchFT ℂ) (i) : Bijective (e Y i) := Arch.bijective_EB ..
  have emap : Coh.Maps (e X) :=
    ⟨Arch.EB_constClass _ _ (1 : ZMod n), fun h => Arch.EB_cupH X (Sp.pt s) h⟩

  have hc : e X 2 (etale.c1 z' X (O1 ℂ _)) = betti.c1 s (ZMod n) X (O1 ℂ _) :=
    z'.EB_c1 X (Sp.pt s) (by rw [Sp.toRingHom_pt]; rfl) (O1 ℂ _)
  refine (transfer (p' := X.toBase) emap (fun _ => Arch.EB_pull _ _) (ebij _) (ebij _)
    hc i).mpr ?_
  exact (betti.BundleFormula.pbf s (ZMod n) (fun _ => True)).pbf trivial trivial
    X.toBase (family_P ℂ r) i

end

section

open CategoryTheory.Limits

variable {k K : Type} [CommRing k] [CommRing K]

def pull (f : k →+* K) (r : ℕ) : (P K (Fin r)).X ⟶ (P k (Fin r)).X :=
  prod.map (Sp.map f) (𝟙 _)

lemma pull_cart (f : k →+* K) (r : ℕ) :
    IsPullback (pull f r) (P K (Fin r)).π (P k (Fin r)).π (Sp.map f) :=
  (IsPullback.of_prod_fst_with_id (Sp.map f) _).flip

lemma pull_O1 (f : k →+* K) (r : ℕ) :
    (pull f r).lineMap (O1 k _) = O1 K _ := by
  let L := PSpace.O1 (Fin r)
  change (prod.map (Sp.map f) (𝟙 (PSpace (Fin r)))).lineMap (Scheme.Hom.lineMap prod.snd L) =
    Scheme.Hom.lineMap prod.snd L
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, prod.map_snd, Category.comp_id]

def cross {X : SchFT k} {Y : SchFT K} (n : ℕ) (f : Y.X ⟶ X.X) (i : ℤ) :
    (etale k (ZMod n)).g X i →+ (etale K (ZMod n)).g Y i :=
  (Et.pullH _ f i).toAddMonoidHom

lemma cross_map {X : SchFT k} {Y : SchFT K} (n : ℕ) (f : Y.X ⟶ X.X) :
    Coh.Maps (cross n f) :=
  ⟨Et.pullH_constClass .., fun h => Et.pullH_cupH f h⟩

lemma pb_change (f : k →+* K) (z : KummerRoot n k) (r : ℕ)
    (h : (Et.pull (ZMod n) (Sp.map f)).Qiso)
    (h' : (Et.pull (ZMod n) (pull f r)).Qiso) :
    PB z r ↔ PB (z.map f) r := by
  apply forall_congr'
  intro i
  refine transfer
    (G := cross (X := SFT.base (Sp k)) (Y := SFT.base (Sp K)) n (Sp.map f))
    (cross_map n (pull f r)) ?_ h' h ?_ i
  · intro j x
    change ((Et.pullH (ZMod n) (pull f r) j) ∘ₗ Et.pullH _ (P k _).π j) x =
      ((Et.pullH _ (P K _).π j) ∘ₗ Et.pullH _ (Sp.map f) j) x
    rw [← Et.pullH_comp, (pull_cart f r).w, Et.pullH_comp]
  · exact (etale.pull_c1_map _ _ _ (pull_cart f r).w (O1 k _)).trans
      (congrArg _ (pull_O1 f r))

end

private lemma base_cart {X Y : Scheme.{0}} (f : X ⟶ Y) :
    IsPullback f (𝟙 _) (𝟙 _) f :=
  .of_vert_isIso ⟨by simp⟩

private lemma torsion (n : ℕ) [NeZero n] : IsAddTorsion (ZMod n) :=
  fun _ => isOfFinAddOrder_of_finite _

section

variable [EtaleAnFacts] [Betti.AnRegular] [ZigComparison] [ArtinComparison]
  [betti.BundleFormula] [SmoothGeneric] [EtProperBaseChange.{0}]

lemma geometric {K : Type} [Field K] [IsAlgClosed K] (z : KummerRoot n K) (r : ℕ) :
    PB z r := by
  have := z.neZero
  obtain ⟨v,_⟩ := RZ.Place.exists_maps_of_injective
    (Int.castRingHom ℂ) (Int.castRingHom K) (Int.cast_injective (α := ℂ))
  have := Deep.strictHenselian_val v.dom
  obtain ⟨z,rfl⟩ := KummerRoot.exists_of_map v.toHom z
  have a := isStrictCenter_closedPoint v.dom
  have b := isStrictCenter_closedPoint K
  have e := IsLocalRing.comap_closedPoint v.toHom
  exact (pb_change v.toHom z r
    (EtProperBaseChange.qiso (base_cart (Sp.map _)) a b e (torsion n))
    (EtProperBaseChange.qiso (pull_cart _ _) a b e (torsion n))).mp
    ((pb_change (algebraMap v.dom ℂ) z r
      (SmoothGeneric.qiso (base_cart _) z.invertible)
      (SmoothGeneric.qiso (pull_cart _ _) z.invertible)).mpr (complex _ _))

end

/-! ### General families -/

lemma proper {X Y : Scheme.{0}} {f : X ⟶ Y} {r L} (h : FamilySpace f r L) :
    IsProper f := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsProper)
  intro y
  obtain ⟨U,hy,u⟩ := h y
  obtain ⟨_,sq,-⟩ := u _ U.ι (by simp)
  refine ⟨U,hy,?_⟩
  rw [← IsPullback.isoIsPullback_hom_snd _ _ (isPullback_morphismRestrict f U).flip sq]
  infer_instance

variable {k : Type} [CommRing k] {X Y : SchFT k} {r : ℕ}

def powers (z : KummerRoot n k) (L : X.X.Line) (j : Fin r) :
    Et.cohom (ZMod n) X.X (2*j.val) :=
  (etale k (ZMod n)).pow X (etale.c1 z _ L) j.val (by omega)

lemma pbf_expand (f : X ⟶ Y) (z : KummerRoot n k) (L : X.X.Line) (i : ℤ) :
    (etale k (ZMod n)).pbfMap f r (etale.c1 z X L) i =
      EtaleHirsch.expand f.hom (powers (r := r) z L) i := by
  apply LinearMap.ext
  intro x
  rw [Coh.pbfMap_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Coh.comm_even _ _ (even_two_mul _)]
  rfl

lemma family
    (hpb : ∀ {K : Type} [Field K] [IsAlgClosed K] (z : KummerRoot n K), PB z r)
    [EtProperBaseChange.{0}]
    (f : X ⟶ Y) (z : KummerRoot n k) {L} (hf : FamilySpace f.hom r L) (i : ℤ) :
    Bijective ((etale k (ZMod n)).pbfMap f r (etale.c1 z X L) i) := by
  have := z.neZero
  have := proper hf
  rw [pbf_expand]
  refine EtaleHirsch.expand_bijective _ (torsion n) _ ?_ i
  intro K _ _ p
  obtain ⟨U,hp,hU⟩ := hf (p default)
  obtain ⟨(l : (P K (Fin r)).X ⟶ X.X),sq,e⟩ := hU _ p (by
    rintro _ ⟨x,rfl⟩; rwa [Subsingleton.elim x default])
  change IsPullback l (P K _).π _ _ at sq
  refine ⟨_,(P K (Fin r)).π,l,sq,fun t => ?_⟩
  let σ := Sp.pre (p ≫ Y.π)
  have over : l ≫ X.π = (P K _).π ≫ Sp.map σ := by
    dsimp only [σ]
    rw [← f.over, ← Category.assoc, sq.w, Sp.map_pre, Category.assoc]
  have e' : (l.lineMap L).Isomorphic (O1 K (Fin r)) := e
  have hc := (etale.pull_c1_map z σ l over L).trans (etale.c1_iso _ e')

  have ee : (fun a : Fin r => Et.pullH (ZMod n) l _ (powers z L a)) =
      powers (z.map σ) (O1 K (Fin r)) := by
    funext a
    unfold powers
    rw [← hc]
    exact (cross_map n l).pow ..
  rw [ee]
  have h := hpb (z.map σ) t
  rw [pbf_expand] at h
  exact h

/-! ### Partition -/

lemma partition (R : Type) [CommRing R] {X : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}}
    (f : ∀ i, U i ⟶ X) (h : Partition f) (j : ℤ) :
    Bijective (fun x => fun i => Et.pullH R (f i) j x) := by
  have := h.isOpenImmersion
  have uniq (p : X.GeomPt) : Subsingleton (Σ i, p.Lift (f i)) := by
    have mem (i : ι) (t : p.Lift (f i)) : p.center ∈ Set.range (f i) :=
      ⟨t.up.center, by rw [← OverPoint.center_push, t.push_up]⟩
    constructor
    rintro ⟨i,x⟩ ⟨l,y⟩
    obtain rfl := (h.partition p.center).unique (mem i x) (mem l y)
    rw [Subsingleton.elim x y]
  rw [← (EtaleSupport.forget_bijective (X := X) R rfl j).of_comp_iff]
  convert (Bijective.piMap (fun i => EtaleSupport.forget_bijective (X := U i) R rfl j)).comp
    (EtaleSupport.partition R Set.univ f (fun _ => rfl)
      (fun p _ => uniq p) isClosed_univ (fun x _ => (h.partition x).exists) j) using 1
  exact funext fun _ => funext fun _ => (EtaleSupport.forget_pull ..).symm

lemma neg (R : Type) [CommRing R] (X : Scheme.{0}) {i : ℤ} (hi : i < 0) :
    Subsingleton (Et.cohom R X i) := by
  have : Subsingleton ((Et.cochain R X).E i) := (Et.coeff_isGE R X).Rsections i hi
  exact inferInstanceAs (Subsingleton ((Et.cochain R X).H i))

lemma finite [EtaleAnFacts] [Betti.AnRegular] [ZigComparison] [ArtinComparison]
    [betti.BundleFormula] [SmoothGeneric] [EtProperBaseChange.{0}]
    (z : KummerRoot n k) (good : SchFT k → Prop) :
    (etale k (ZMod n)).BundleFormula (etale.c1 z) good where
  toLaw := etale.law _ _
  toC1Law := etale.c1Law _ _
  neg {X} _ _ := neg _ X.X
  partition _ _ _ _ _ f hf := partition _ (fun i => (f i).hom) hf
  pbf _ _ f _ _ := family (fun z => geometric z _) f z

/-! ### Adic versions -/

open Et Deep

variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma eval_rat {ι : Type*} [Finite ι] (A : ι → ATower ℓ) :
    Bijective (fun x => fun a => (ATower.eval A a).rat x) := by
  classical
  let := Fintype.ofFinite ι
  convert (TensorProduct.piRight _ ℚ_[ℓ] _ _).bijective.comp
    ((ATower.piLim A).baseChange _ ℚ_[ℓ] _ _).bijective using 1
  funext x a
  obtain ⟨q,y,rfl⟩ := (ATower.pi A).exists_tmul x
  rw [ATower.Hom.rat_tmul, Function.comp_apply, LinearEquiv.baseChange_tmul,
    TensorProduct.piRight_apply]
  rfl

lemma partition_adic (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}}
    {ι : Type} [Finite ι] {U : ι → Scheme.{0}}
    (f : ∀ i, U i ⟶ X) (h : Partition f) (j : ℤ) :
    Bijective (fun x => fun i => pullZ ℓ j (f i) x) ∧
    Bijective (fun x => fun i => pullQ ℓ j (f i) x) := by
  let k := ATower.Hom.pi (fun i => pullTower ℓ j (f i))
  have hh n : Bijective (k.f n) := partition _ f h j
  refine ⟨(ATower.piLim _).bijective.comp (k.lim_bijective hh), ?_⟩
  convert (eval_rat _).comp (k.rat_bijective hh) using 1
  funext x i
  rw [comp_apply, ← LinearMap.comp_apply, ← ATower.Hom.comp_rat]
  rfl

lemma neg_adic (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) {i : ℤ} (hi : i < 0) :
    Subsingleton (cohomZ X ℓ i) ∧ Subsingleton (cohomQ X ℓ i) := by
  have : Subsingleton (tower X ℓ i).Lim :=
    ⟨fun _ _ => ATower.Lim.ext fun _ => (neg _ _ hi).elim _ _⟩
  refine ⟨this,?_⟩
  change Subsingleton (TensorProduct ℤ_[ℓ] ℚ_[ℓ] (tower X ℓ i).Lim)
  infer_instance

def red (ℓ : ℕ) [Fact ℓ.Prime] (X : SchFT k) {a b : ℕ} (h : a ≤ b) (i : ℤ) :
    (etale k (ZMod (ℓ^b))).g X i →+ (etale k (ZMod (ℓ^a))).g X i :=
  (tower X.X ℓ i).map h

lemma red_maps (ℓ : ℕ) [Fact ℓ.Prime] (X : SchFT k) {a b : ℕ} (h : a ≤ b) :
    Coh.Maps (red ℓ X h) where
  one := by
    have e := (oneZ X.X ℓ).compat h
    rw [oneZ_apply, oneZ_apply] at e
    exact e
  cup e := (cupTower ℓ e).comm h

section

variable (r) (f : X ⟶ Y) (z : EtBasis ℓ k) (L : X.X.Line)

def pfTower (i : ℤ) :
    (ATower.pi (fun j : Fin r => tower Y.X ℓ (i - 2*j.val))).Hom (tower X.X ℓ i) where
  f a := ((etale k (ZMod (ℓ^a))).pbfMap f r (etale.c1 (z.atLevel a) X L) i).toAddMonoidHom
  comm {a b} h x := by
    have c : red ℓ X h 2 (etale.c1 (z.atLevel b) X L) = etale.c1 (z.atLevel a) X L :=
      (etaleZ.c1 z X L).compat h
    have e := map_pbf (p := f) (p' := f) (G := red ℓ Y h)
      (red_maps ℓ X h) (fun j => (pullTower ℓ j f.hom).comm h)
      r (etale.c1 (z.atLevel b) X L) i x
    rw [c] at e
    exact e

lemma pf_lim (i : ℤ) (x) :
    (pfTower r f z L i).lim x =
      (etaleZ k ℓ).pbfMap f r (etaleZ.c1 z X L) i (ATower.piLim _ x) := by
  symm
  apply etaleZ.level_ext ℓ
  intro a
  exact map_pbf (p := f) (p' := f)
    (F := fun i => (etaleZ.level ℓ a X i).toAddMonoidHom)
    (G := fun i => (etaleZ.level ℓ a Y i).toAddMonoidHom)
    ⟨etaleZ.level_one _ _ _, fun _ => etaleZ.level_cup _ _ _⟩
    (fun _ _ => rfl) _ _ _ _

lemma pf_rat_toRat (i : ℤ) (x) :
    (pfTower r f z L i).rat (ATower.toRat _ x) =
      (etaleQ k ℓ).pbfMap f r (etaleQ.c1 z X L) i
        (fun j => (ATower.eval _ j).rat (ATower.toRat _ x)) := by
  simp only [ATower.Hom.rat_toRat, pf_lim]
  exact map_pbf (p := f) (p' := f)
    (F := fun i => (etaleZ.toQ ℓ X i).toAddMonoidHom)
    (G := fun i => (etaleZ.toQ ℓ Y i).toAddMonoidHom)
    ⟨etaleZ.toQ_one _ _, fun _ => etaleZ.toQ_cup _ _⟩
    (fun _ => etaleZ.toQ_pull _ f) r (etaleZ.c1 z X L) i (ATower.piLim _ x)

lemma pf_rat (i : ℤ) (x) :
    (pfTower r f z L i).rat x =
      (etaleQ k ℓ).pbfMap f r (etaleQ.c1 z X L) i (fun j => (ATower.eval _ j).rat x) := by
  obtain ⟨q,y,rfl⟩ := ATower.exists_smul_toRat _ x
  simp only [map_smul, pf_rat_toRat]
  exact (map_smul _ q _).symm

lemma pf_adic [EtaleAnFacts] [Betti.AnRegular] [ZigComparison] [ArtinComparison]
    [betti.BundleFormula] [SmoothGeneric] [EtProperBaseChange.{0}]
    (h : FamilySpace f.hom r L) (i : ℤ) :
    Bijective ((etaleZ k ℓ).pbfMap f r (etaleZ.c1 z X L) i) ∧
    Bijective ((etaleQ k ℓ).pbfMap f r (etaleQ.c1 z X L) i) := by
  have h' a : Bijective ((pfTower r f z L i).f a) :=
    (finite (z.atLevel a) (fun _ => True)).pbf trivial trivial _ h _
  constructor
  · rw [← (ATower.piLim (fun j : Fin r => tower Y.X ℓ (i - 2*j.val))).bijective.of_comp_iff]
    convert! (pfTower r f z L i).lim_bijective h' using 1
    exact (funext (pf_lim r f z L i)).symm
  · rw [← (eval_rat (fun j : Fin r => tower Y.X ℓ (i - 2*j.val))).of_comp_iff]
    convert! (pfTower r f z L i).rat_bijective h' using 1
    exact (funext (pf_rat r f z L i)).symm

end

end OAI.NumberTheory.Transcendence.PeriodRelations.EtaleProjective

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

theorem EtaleBundleFormula.assemblyStep [EtaleAnFacts] [Betti.AnRegular] [ZigComparison] [ArtinComparison]
    [betti.BundleFormula] [SmoothGeneric] [EtProperBaseChange.{0}] :
    EtaleBundleFormula where
  finite := EtaleProjective.finite
  integral {_} _ {ℓ} _ z _ := {
    toLaw := etaleZ.law ℓ _
    toC1Law := etaleZ.c1Law z _
    neg {X} _ _ hi := (EtaleProjective.neg_adic ℓ X.X hi).1
    partition _ _ _ _ _ f hf i := (EtaleProjective.partition_adic ℓ (fun j => (f j).hom) hf i).1
    pbf _ _ f _ _ h i := (EtaleProjective.pf_adic _ f z _ h i).1 }
  rational {_} _ {ℓ} _ z _ := {
    toLaw := etaleQ.law ℓ _
    toC1Law := etaleQ.c1Law z _
    neg {X} _ _ hi := (EtaleProjective.neg_adic ℓ X.X hi).2
    partition _ _ _ _ _ f hf i := (EtaleProjective.partition_adic ℓ (fun j => (f j).hom) hf i).2
    pbf _ _ f _ _ h i := (EtaleProjective.pf_adic _ f z _ h i).2 }

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
