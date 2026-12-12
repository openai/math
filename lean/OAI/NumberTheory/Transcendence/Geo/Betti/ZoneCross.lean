module

public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneCup
public import OAI.NumberTheory.Transcendence.Geo.Betti.Kunneth
import OAI.NumberTheory.Transcendence.Geo.Cx.KunnethExact

/-!
# External products and Künneth for zones

In particular, with the usual MV-finiteness and flatness assumptions,
we have the Künneth isomorphism for a product of two relative zones,
both either of closed type or of open type.
-/

@[expose] public section
noncomputable section

open Set Topology Function

namespace OAI.NumberTheory.Transcendence.Betti.Zone

open Cx

variable {R : Type} [CommRing R]
  {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]
  {r r' : Zone X} {s s' : Zone Y} {t t' : Zone Z} {u : Zone W}
  {i j k : ℤ} {S : Set X} {T : Set Y} {U : Set Z}

/-! ### External pairings -/

def crossZ (R : Type) [CommRing R]
    (f : C(Z, X)) (g : C(Z, Y)) (h : pre f r * pre g s ≤ t) :
    Pairing (cx R r) (cx R s) (cx R t) :=
  (cupZ R h).pre (pullZ f le_rfl) (pullZ g le_rfl)

section

variable (f : C(Z, X)) (g : C(Z, Y)) (p : pre f r * pre g s ≤ t)

lemma crossZ_bilin : (crossZ R f g p).Bilinear R :=
  (cupZ_bilin p).pre (pullZ_linear R _ _) (pullZ_linear R _ _)

lemma crossZ_relax_left (q : pre f r' * pre g s ≤ t') (a : r ≤ r') (b : t ≤ t') :
    (crossZ R f g p).Maps (crossZ R f g q)
      (relax a) (.id _) (relax b) := by
  intro i j k h x y
  obtain ⟨_,_,rfl⟩ := elt_surj x
  obtain ⟨_,_,rfl⟩ := elt_surj y
  simp only [crossZ,Pairing.pre_f_apply,relax_elt,Hom.id_f,AddMonoidHom.id_apply,
    pullZ_elt,cupZ_elt]

def crossZH (f : C(Z, X)) (g : C(Z, Y)) (p : pre f r * pre g s ≤ t) (h : i+j=k) :
    H R r i →ₗ[R] H R s j →ₗ[R] H R t k :=
  (crossZ R f g p).HLinear (crossZ_bilin f g p) h

variable (h : i+j=k) (x : H R r i) (y : H R s j)

lemma crossZH_apply : crossZH f g p h x y = (crossZ R f g p).H h x y := rfl

lemma crossZH_eq : crossZH f g p h x y =
    cupZH p h (pullZH f le_rfl x) (pullZH g le_rfl y) :=
  Pairing.pre_H_apply ..

lemma crossZH_eq' {r' s' : Zone Z} (a : pre f r ≤ r') (b : pre g s ≤ s') (q : r'*s' ≤ t) :
    crossZH f g p h x y = cupZH q h (pullZH f a x) (pullZH g b y) := by
  rw [← relax_pullZH f le_rfl a, ← relax_pullZH g le_rfl b,
    cup_relaxH_left,cup_relaxH_right,crossZH_eq]

include p in
lemma pre_cross (z : C(W, Z)) (q : pre z t ≤ u) :
    pre (f.comp z) r * pre (g.comp z) s ≤ u :=
  (pre_mono z p).trans q

lemma pullZH_cross (z : C(W, Z)) (q : pre z t ≤ u) :
    pullZH z q (crossZH f g p h x y) =
      crossZH _ _ (pre_cross f g p z q) h x y := by
  let pq := pre_cross f g p z q
  have hx := pullZH_comp (s := pre f r) (t := pre (f.comp z) r) f z le_rfl le_rfl x
  have hy := pullZH_comp (s := pre g s) (t := pre (g.comp z) s) g z le_rfl le_rfl y
  refine (congrArg (pullZH z q) (crossZH_eq f g p h x y)).trans ?_
  refine (pullZH_cup p pq z le_rfl le_rfl q h (pullZH f le_rfl x) (pullZH g le_rfl y)).trans ?_
  exact (congrArg₂ (fun a b => cupZH pq h a b) hx hy).trans
    (crossZH_eq (f.comp z) (g.comp z) pq h x y).symm

lemma relaxH_cross (q : t ≤ t') :
    relaxH q (crossZH f g p h x y) = crossZH f g (p.trans q) h x y :=
  pullZH_cross f g p h x y (.id Z) q

lemma kun_pull (z : C(W, Z)) (q : pre z t ≤ u)
    (iso : ∀ k, Bijective (pullZH (K := R) (i := k) z q))
    (kun : (crossZ R f g p).Kunneth R) :
    (crossZ R _ _ (pre_cross f g p z q)).Kunneth R :=
  (Pairing.kunneth_iff_of_bijective kun.bilinear (crossZ_bilin ..)
    (fun _ => .id) (fun _ => .id) (pullZ z q).H
    (fun h x y => pullZH_cross f g p h x y z q)
    (fun _ => bijective_id) (fun _ => bijective_id) iso).mp kun

lemma pre_rel_cross (e : U ⊆ f ⁻¹' S ∪ g ⁻¹' T) :
    pre f (rel S) * pre g (rel T) ≤ rel U :=
  ⟨fun _ _ => .inr ⟨trivial,trivial⟩,e⟩

lemma pre_ord_cross (e : U ⊆ f ⁻¹' S ∪ g ⁻¹' T) :
    pre f (ord S) * pre g (rel T) ≤ ord U :=
  ⟨fun _ hx => (e hx).elim (fun h => .inr ⟨h,trivial⟩)
    (fun h => .inl (.inr h)),empty_subset _⟩

lemma pre_one_cross (T : Set Y) : pre f 1 * pre g (rel T) ≤ 1 :=
  pre_ord_cross f g (fun _ _ => .inl trivial)

lemma δ_cross (e : U ⊆ f ⁻¹' S ∪ g ⁻¹' T)
    {i' k' : ℤ} (h : i+j=k) (hi : i+1=i') (hk : k+1=k')
    (x : H R (ord S) i) (y : H R (rel T) j) :
    (shortExact (rel U)).δ hk (crossZH f g (pre_ord_cross f g e) h x y) =
      crossZH f g (pre_rel_cross f g e) (by omega)
        ((shortExact (rel S)).δ hi x) y :=
  (shortExact (rel S)).δ_pair_left (shortExact (rel U))
    _ (crossZ R f g (pre_one_cross f g T)) _
    (crossZ_relax_left f g (pre_rel_cross f g e) _ _ _)
    (crossZ_relax_left f g _ (pre_ord_cross f g e) _ _)
    h hi hk x y

end

/-! ### Product zones -/

local notation "L" => (ContinuousMap.fst : C(X × Y, X))
local notation "P" => (ContinuousMap.snd : C(X × Y, Y))

def comb (S : Set X) (T : Set Y) : Set (X × Y) := Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' T

lemma pre_comb (S : Set X) (T : Set Y) :
    pre L (rel S) * pre P (rel T) ≤ rel (comb S T) :=
  pre_rel_cross L P Subset.rfl

/-- Ordinary on the left, relative on the right. No knowledge outside S. -/
@[simps!] def mix (S : Set X) (T : Set Y) : Zone (X × Y) :=
  ⟨Prod.fst ⁻¹' S, S ×ˢ T, fun _ h => h.1⟩

lemma pre_mix (S : Set X) (T : Set Y) :
    pre L (ord S) * pre P (rel T) ≤ mix S T :=
  ⟨fun _ h => .inr ⟨h,trivial⟩,fun _ h => .inr h.2⟩

section

variable (S T)

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma comb_le_mix : rel (comb S T) ≤ mix univ T :=
  ⟨subset_univ _, fun _ h => .inr h.2⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma mix_le_mix : mix univ T ≤ mix S T :=
  ⟨fun _ _ => trivial,fun _ h => ⟨trivial,h.2⟩⟩

lemma exact_mix : Exact ((relax (A := R) (comb_le_mix S T)).f i)
    ((relax (mix_le_mix S T)).f i) := by
  intro x
  constructor
  · obtain ⟨a,ha,rfl⟩ := elt_surj x
    rw [relax_elt,elt_eq_zero]
    intro h
    have hv : Van (comb S T) a := fun _ hx => hx.elim (h _) (fun hy => ha _ ⟨trivial,hy⟩)
    exact ⟨elt _ a hv,relax_elt _ _⟩
  · rintro ⟨y,rfl⟩
    change ((relax (mix_le_mix S T)).comp _).f i y = _
    rw [relax_comp,relax_zero ((comb_le_mix S T).trans (mix_le_mix S T)) (fun _ h => .inl h)]
    rfl

open TopologicalSpace in
lemma shortExact_mix [MetrizableSpace X] [MetrizableSpace Y]
    (good : (IsOpen S ∧ IsOpen T) ∨ (IsClosed S ∧ IsClosed T)) :
    ShortExact (relax (A := R) (comb_le_mix S T)) (relax (mix_le_mix S T)) where
  exact _ := exact_mix S T
  inj _ := relax_inj _ (fun _ _ => .inl trivial)
  surj _ := relax_surj_glue _ (fun _ h => ⟨h.1,h.2.2⟩)
    (good.imp (fun h => ⟨h.1.preimage continuous_fst,isOpen_univ.prod h.2⟩)
      (fun h => ⟨h.1.preimage continuous_fst,isClosed_univ.prod h.2⟩))

end

/-- A regular pair, boundary parameterized. -/
structure RegularPair (a : C(W, X)) (S : Set X) : Prop where
  reg : BettiRegular X
  param : BettiRegular W
  emb : IsEmbedding a
  img : range a = S

namespace RegularPair

variable {a : C(W, X)}

lemma model (ha : RegularPair a S) : Models a S :=
  .of_reg _ ha.emb ha.img ha.reg ha.param

lemma univ (h : BettiRegular X) : RegularPair (.id X) Set.univ :=
  ⟨h,h,.id,range_id⟩

lemma sub (h : BettiRegular X) (hs : BettiRegular S) :
    RegularPair (subVal S) S :=
  ⟨h,hs,.subtypeVal,Subtype.range_val⟩

lemma abs_bij (ha : RegularPair a S) (i : ℤ) :
    Bijective (readAbs (A := R) (i := i) (ord S) a ha.model.mem) :=
  ha.model.bijective i

lemma rel_bij (ha : RegularPair a S) (i : ℤ) :
    Bijective (readRel (A := R) (i := i) (rel S) a (.id X) (fun _ => trivial) ha.model.mem) :=
  readRel_bijective (r := rel S) (f := .id X) a (.id X) ha.model _

variable {b : C(Z, Y)}
  (ha : RegularPair a S) (hb : RegularPair b T)

include ha hb in
lemma prod : RegularPair (a.prodMap b) (S ×ˢ T) :=
  ⟨ha.reg.prod hb.reg,ha.param.prod hb.param,ha.emb.prodMap hb.emb,
    by rw [← ha.img, ← hb.img]; exact range_prodMap⟩

def readMix (ha : RegularPair a S) (hb : RegularPair b T) :
    H R (mix S T) i →ₗ[R] relCohom R ((ContinuousMap.id W).prodMap b) i :=
  readRel _ _ (a.prodMap (.id Y)) (fun p => ha.model.mem p.1)
    (fun p => ⟨ha.model.mem p.1,hb.model.mem p.2⟩)

include ha hb in
lemma prodId : RegularPair (a.prodMap (.id Y)) (mix S T).dom := by
  simpa [prod_univ] using ha.prod (univ hb.reg)

lemma mix_bij (i : ℤ) : Bijective (readMix (R := R) (i := i) ha hb) :=
  readRel_bijective (r := mix S T) ((ContinuousMap.id W).prodMap b)
    (ha.prodId hb).model (ha.prod hb).model _

lemma readMix_cross (h : i+j=k) (x : H R (ord S) i) (y : H R (rel T) j) :
    ha.readMix hb (crossZH _ _ (pre_mix S T) h x y) =
      relExtCupRightH h (readAbs (ord S) a ha.model.mem x)
        (readRel (rel T) b (.id Y) (fun _ => trivial) hb.model.mem y) := by
  let u := (ContinuousMap.id W).prodMap b
  let f := a.prodMap (ContinuousMap.id Y)
  let p : C(X × Y, X) := .fst
  let q : C(X × Y, Y) := .snd
  have h₁ (z : W × Y) : f z ∈ (pre p (ord S)).dom := ha.model.mem z.1
  have h₂ (z : W × Y) : f z ∈ (pre q (rel T)).dom := trivial
  have hb' (z : W × Z) : f (u z) ∈ (pre q (rel T)).bd := hb.model.mem z.2
  refine (congrArg (ha.readMix hb) (crossZH_eq p q (pre_mix S T) h x y)).trans ?_
  refine (readRel_cup (pre_mix S T) u f h₁ h₂ (fun z => ha.model.mem z.1)
    hb' (fun z => ⟨ha.model.mem z.1, hb.model.mem z.2⟩) h
    (pullZH p le_rfl x) (pullZH q le_rfl y)).trans ?_
  have e₁ := readAbs_pullZH p (le_refl (pre p (ord S))) f h₁ x
  have e₂ := readRel_pullZH q (le_refl (pre q (rel T))) u f h₂ hb' y
  refine (congrArg₂ (fun x y => relCupRightH h x y)
    (e₁.trans (pullH_readAbs a ha.model.mem (.fst : C(W × Y, W)) x).symm)
    (e₂.trans (relPullH_readRel (r := rel T) (u := b) u (.snd : C(W × Y, Y))
      (.snd : C(W × Z, Z)) rfl (.id Y) (fun _ => trivial) hb.model.mem y).symm)).trans ?_
  exact (relExtCupRightH_eq h _ _).symm

include ha hb

lemma kun_mix (h : (relExtCupRightMul W b R).Kunneth R) :
    (crossZ R _ _ (pre_mix S T)).Kunneth R :=
  (Pairing.kunneth_iff_of_bijective (crossZ_bilin ..) h.bilinear
    _ _ (fun _ => (ha.readMix hb).toAddMonoidHom) (ha.readMix_cross hb)
    ha.abs_bij hb.rel_bij (ha.mix_bij hb)).mpr h

lemma kun_comb (fx : MVFinite X) (fs : MVFinite W)
    (flat : ∀ i, Module.Flat R (H R (rel T) i))
    (good : (IsOpen S ∧ IsOpen T) ∨ (IsClosed S ∧ IsClosed T)) :
    (crossZ R _ _ (pre_comb S T)).Kunneth R := by
  have flat' : ∀ i, Module.Flat R (relCohom R b i) :=
    fun i => Module.Flat.of_linearEquiv (LinearEquiv.ofBijective _ (hb.rel_bij i)).symm
  have := ha.reg.metrizable
  have := hb.reg.metrizable
  exact ((shortExact (rel S)).pairLeft (shortExact_mix S T good)
    (crossZ_relax_left _ _ (pre_comb S T) (pre_mix _ T) _ _)
    (crossZ_relax_left _ _ _ (pre_mix S T) _ _)).left
    ((shortExact (rel S)).linear_les (relax_linear R _) (relax_linear R _))
    flat (crossZ_bilin ..)
    ((univ ha.reg).kun_mix hb (fx.kunneth_relRight b flat'))
    (ha.kun_mix hb (fs.kunneth_relRight b flat'))

end RegularPair

lemma pullZH_bij {f : C(Y, X)} (h : pre f r ≤ s)
    (q : (pullZ (A := R) f h).Qiso) (i : ℤ) :
    Bijective (pullZH (K := R) (i := i) (f : C(Y,X)) h) := by
  change Bijective (fun x => pullZH f h x)
  simp only [pullZH_apply]
  exact q i

lemma bij_rel_homeo (f : Y ≃ₜ X) (e : T = f ⁻¹' S)
    (h : pre f (rel S) ≤ rel T) :
    ∀ i, Bijective (pullZH (K := R) (i := i) (f : C(Y,X)) h) := by
  apply pullZH_bij
  exact qiso_pullZ_open (A := R) (f : C(Y,X)) h f.isOpenEmbedding (by simp) (by simp [e])

lemma kun_comb_pull (k : (crossZ R _ _ (pre_comb S T)).Kunneth R)
    (z : Z ≃ₜ X × Y) (e : U = z ⁻¹' comb S T) :
    (crossZ R _ _ (pre_rel_cross (U := U) (S := S) (T := T)
      ((L).comp z) ((P).comp z) e.le)).Kunneth R := by
  have h : pre z (rel (comb S T)) ≤ rel U := pre_rel e.le
  refine kun_pull L P (pre_comb S T) (z : C(Z,X × Y)) h ?_ k
  exact bij_rel_homeo z e h

end OAI.NumberTheory.Transcendence.Betti.Zone
