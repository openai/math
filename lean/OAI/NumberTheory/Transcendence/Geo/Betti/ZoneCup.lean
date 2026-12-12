module

public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneCompare
public import OAI.NumberTheory.Transcendence.Geo.Betti.CupFlip

/-!
# Cup product of zone cochains

Functorial cup calculus, including support/restriction via zone multiplication.
Descend both AW and its symmetry homotopy. Compatibility with comparison
to absolute and relative cohomology.
-/

@[expose] public section
noncomputable section

open Set

namespace OAI.NumberTheory.Transcendence.Betti.Zone

open Cx

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R : Type} [CommRing R] {i j k : ℤ}
  {r s t : Zone X}

/-! ### Bilinear descent -/

abbrev Raw (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (i j k : ℤ) :=
  (cochain R X).E i →+ (cochain R X).E j →+ (cochain R X).E k

def LocalBi (p : Raw R X i j k) : Prop :=
  ∀ x a b, (germ x).f i a = 0 ∨ (germ x).f j b = 0 → (germ x).f k (p a b) = 0

lemma congrElt {a b : (cochain R X).E i} {ha : Van r.bd a} {hb : Van r.bd b}
    (e : a = b) : elt r a ha = elt r b hb := by subst e; rfl

namespace LocalBi

variable {p : Raw R X i j k} (hp : LocalBi p) (h : r * s ≤ t)
  {a a' : (cochain R X).E i} {b b' : (cochain R X).E j}

include hp

include h in
lemma van (ha : Van r.bd a) (hb : Van s.bd b) : Van t.bd (p a b) :=
  fun x hx => hp x _ _ ((h.2 hx).imp (ha x) (hb x))

lemma germ_congr {x : X} (ha : (germ x).f i a = (germ x).f i a')
    (hb : (germ x).f j b = (germ x).f j b') :
    (germ x).f k (p a b) = (germ x).f k (p a' b') := by
  have e := hp x (a-a') b (.inl (by rw [map_sub,ha,sub_self]))
  have e' := hp x a' (b-b') (.inr (by rw [map_sub,hb,sub_self]))
  rw [map_sub,AddMonoidHom.sub_apply,map_sub,sub_eq_zero] at e
  rw [map_sub,map_sub,sub_eq_zero] at e'
  exact e.trans e'

lemma exists_elt (x : (cx R r).E i) (y : (cx R s).E j) :
    ∃ z, ∀ a b ha hb, elt r a ha = x → elt s b hb = y →
      z = elt t (p a b) (hp.van h ha hb) := by
  obtain ⟨a,ha,rfl⟩ := elt_surj x
  obtain ⟨b,hb,rfl⟩ := elt_surj y
  refine ⟨elt _ _ (hp.van h ha hb),fun a' b' ha' hb' ea eb => (elt_eq ..).mpr (fun x hx => ?_)⟩
  rcases h.1 hx with (h|h)|⟨u,v⟩
  · rw [hp x _ _ (.inl (ha x h)),hp x _ _ (.inl (ha' x h))]
  · rw [hp x _ _ (.inr (hb x h)),hp x _ _ (.inr (hb' x h))]
  · exact hp.germ_congr ((elt_eq ..).mp ea.symm _ u) ((elt_eq ..).mp eb.symm _ v)

def out (x : (cx R r).E i) (y : (cx R s).E j) := (hp.exists_elt h x y).choose

lemma out_elt (ha : Van r.bd a) (hb : Van s.bd b) :
    hp.out h (elt r a ha) (elt s b hb) = elt t (p a b) (hp.van h ha hb) :=
  (hp.exists_elt h _ _).choose_spec _ _ _ _ rfl rfl

def desc : (cx R r).E i →+ (cx R s).E j →+ (cx R t).E k := by
  refine biAdd (hp.out h) ?_ ?_
  all_goals
    intro x y z
    obtain ⟨_,_,rfl⟩ := elt_surj x
    obtain ⟨_,_,rfl⟩ := elt_surj y
    obtain ⟨_,_,rfl⟩ := elt_surj z
    rw [add_elt,out_elt,out_elt,out_elt,add_elt]
    exact congrElt (by simp)

lemma desc_elt (ha : Van r.bd a) (hb : Van s.bd b) :
    hp.desc h (elt r a ha) (elt s b hb) = elt t (p a b) (hp.van h ha hb) :=
  hp.out_elt h ha hb

end LocalBi

open CategoryTheory in
lemma localBi_of_natural
    (p : ∀ K : SSet.{0}, (SS.cochain R K).E i →+ (SS.cochain R K).E j →+ (SS.cochain R K).E k)
    (h : ∀ K (f : K ⟶ sing X) a b, (SS.pull R f).f k (p _ a b) =
      p K ((SS.pull R f).f i a) ((SS.pull R f).f j b)) :
    LocalBi (X := X) (p (sing X)) := by
  intro x a b h0
  let T := Test.all X
  have he (S : Set T) : (Test.res S).f k (p T.K a b) =
      p _ ((Test.res S).f i a) ((Test.res S).f j b) :=
    h _ (T.val S).app a b
  refine (Test.germ_zero (X := T)).mpr ?_
  rcases h0 with h0 | h0 <;>
    obtain ⟨U,hx,hv⟩ := (Test.germ_zero (X := T)).mp h0 <;>
    exact ⟨U,hx,(he U).trans (by rw [hv]; simp)⟩

lemma cup_local (h : i+j=k) : LocalBi ((cupMul X R).f h) :=
  localBi_of_natural (fun K => (SS.cupMul K R).f h)
    (fun _ f => SS.cup_pull _ f h)

lemma flip_local (h : i+j-1=k) : LocalBi (X := X) ((SS.cupMulFlip (sing X) R).s h) :=
  localBi_of_natural (fun K => (SS.cupMulFlip K R).s h)
    (fun _ f => SS.cupFlip_pull _ _ mul_comm f h)

/-! ### Cup -/

lemma Van.zsmul {a : (cochain R X).E i} {S : Set X} (ha : Van S a) (m : ℤ) :
    Van S (m • a) :=
  fun x hx => (map_zsmul _ _ _).trans (by rw [ha x hx,smul_zero])

lemma zsmul_elt {a : (cochain R X).E i} (ha : Van r.bd a) (m : ℤ) :
    m • elt r a ha = elt r (m • a) (ha.zsmul m) := rfl

def cupZ (R : Type) [CommRing R] (p : r*s ≤ t) :
    Pairing (cx R r) (cx R s) (cx R t) where
  f h := (cup_local h).desc p
  leibniz h hi hj hk x y := by
    obtain ⟨a,_,rfl⟩ := elt_surj x
    obtain ⟨b,_,rfl⟩ := elt_surj y
    rw [LocalBi.desc_elt,d_elt,d_elt,d_elt,LocalBi.desc_elt,LocalBi.desc_elt,
        zsmul_elt,add_elt]
    exact congrElt ((cupMul X R).leibniz h hi hj hk a b)

variable (p : r*s ≤ t) {a : (cochain R X).E i} {b : (cochain R X).E j}

lemma cupZ_elt (h : i+j=k) (ha : Van r.bd a) (hb : Van s.bd b) :
    (cupZ R p).f h (elt r a ha) (elt s b hb) =
      elt t ((cupMul X R).f h a b) ((cup_local h).van p ha hb) :=
  LocalBi.desc_elt ..

lemma cupZ_bilin : (cupZ R p).Bilinear R where
  left _ _ _ h c x y := by
    obtain ⟨a,_,rfl⟩ := elt_surj x
    obtain ⟨b,_,rfl⟩ := elt_surj y
    rw [smul_elt,cupZ_elt,cupZ_elt,smul_elt]
    exact congrElt (cupMul_bilinear.left h c a b)
  right _ _ _ h c x y := by
    obtain ⟨a,_,rfl⟩ := elt_surj x
    obtain ⟨b,_,rfl⟩ := elt_surj y
    rw [smul_elt,cupZ_elt,cupZ_elt,smul_elt]
    exact congrElt (cupMul_bilinear.right h c a b)

def cupZ_flip (p : r*s ≤ t) :
    (cupZ R p).Homotopy (cupZ (r := s) (s := r) R (by rw [mul_comm]; exact p)).flip where
  s h := (flip_local h).desc p
  d_s h hi hj hk x y := by
    obtain ⟨a,_,rfl⟩ := elt_surj x
    obtain ⟨b,_,rfl⟩ := elt_surj y
    simp only [LocalBi.desc_elt,d_elt,cupZ_elt,Pairing.flip_f_apply,zsmul_elt,add_elt,sub_elt]
    exact congrElt ((SS.cupMulFlip (sing X) R).d_s h hi hj hk a b)

lemma cupZ_assoc {rs st u : Zone X}
    (p : r*s ≤ rs) (q : s*t ≤ st) (l : rs*t ≤ u) (m : r*st ≤ u) :
    (cupZ R p).Assoc (cupZ R l) (cupZ R q) (cupZ R m) := by
  intro _ _ _ _ _ _ h g e x y z
  obtain ⟨a,_,rfl⟩ := elt_surj x
  obtain ⟨b,_,rfl⟩ := elt_surj y
  obtain ⟨c,_,rfl⟩ := elt_surj z
  simp only [cupZ_elt]
  exact congrElt (cupMul_dga.assoc h g e a b c)

lemma cupZ_pull {u v w : Zone Y} (q : u*v ≤ w) (f : C(Y, X))
    (hu : pre f r ≤ u) (hv : pre f s ≤ v) (hw : pre f t ≤ w) :
    (cupZ R p).Maps (cupZ R q) (pullZ f hu) (pullZ f hv) (pullZ f hw) := by
  intro _ _ _ h x y
  obtain ⟨a,_,rfl⟩ := elt_surj x
  obtain ⟨b,_,rfl⟩ := elt_surj y
  simp only [cupZ_elt,pullZ_elt]
  exact congrElt (cup_pull _ f h a b)


lemma cupZ_toAll :
    (cupMul X R).Maps (cupZ R (show 1 * 1 ≤ (1 : Zone X) by simp))
      (toAll R X) (toAll R X) (toAll R X) :=
  fun _ _ _ h _ _ => (cupZ_elt _ h Van.empty Van.empty).symm

omit [TopologicalSpace X] in
lemma one_mul_le (r : Zone X) : 1 * r ≤ r := by simp

omit [TopologicalSpace X] in
lemma mul_one_le (r : Zone X) : r * 1 ≤ r := by simp

lemma cupZ_unit (x : (cx R r).E i) :
    (cupZ R (one_mul_le r)).f (zero_add i) ((toAll R X).f 0 (aug X 1)) x = x := by
  obtain ⟨a,_,rfl⟩ := elt_surj x
  erw [toAll_apply,cupZ_elt]
  exact congrElt (cupMul_dga.one_mul a)

/-! ### Cohomology -/

def cupZH (p : r*s ≤ t) (h : i+j=k) : H R r i →ₗ[R] H R s j →ₗ[R] H R t k :=
  (cupZ R p).HLinear (cupZ_bilin _) h

lemma cupZH_apply (h : i+j=k) (x : H R r i) (y : H R s j) :
    cupZH p h x y = (cupZ R p).H h x y := rfl

lemma cupZH_comm (h : i+j=k) (x : H R r i) (y : H R s j) :
    cupZH p h x y = sign (i*j) •
      cupZH (show s*r ≤ t by rw [mul_comm]; exact p) (show j+i=k by omega) y x := by
  rw [cupZH_apply,cupZH_apply,(cupZ_flip p).H_eq h,Pairing.flip_H_apply]

lemma cupZH_assoc {rs st u : Zone X} {ij jk m : ℤ}
    (p : r*s ≤ rs) (q : s*t ≤ st) (l : rs*t ≤ u) (d : r*st ≤ u)
    (h : i+j=ij) (g : j+k=jk) (e : ij+k=m)
    (x : H R r i) (y : H R s j) (z : H R t k) :
    cupZH l e (cupZH p h x y) z = cupZH d (by omega) x (cupZH q g y z) :=
  (cupZ_assoc p q l d).H h g e x y z

lemma allEquiv_cupH (h : i+j=k) (x : cohom R X i) (y : cohom R X j) :
    allEquiv (cupH h x y) = cupZH (one_mul_le 1) h (allEquiv x) (allEquiv y) :=
  cupZ_toAll.H h x y

def unitZ (R X : Type) [CommRing R] [TopologicalSpace X] : H R (1 : Zone X) 0 :=
  allEquiv (constClass X 1)

lemma unit_cupZH (x : H R r i) :
    cupZH (one_mul_le r) (zero_add i) (unitZ R X) x = x := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  rw [unitZ,← cl_aug,allEquiv_apply,Hom.H_cl _ (cycle_aug _),cupZH_apply,
    Pairing.H_cl _ _ ((cycle_aug _).map _) hx,cupZ_unit]

lemma cupZH_unit (x : H R r i) :
    cupZH (mul_one_le r) (add_zero i) x (unitZ R X) = x := by
  rw [cupZH_comm,mul_zero,sign_zero,one_smul,unit_cupZH]

lemma pullZH_unit (f : C(Y, X)) :
    pullZH f (preOne f) (unitZ R X) = unitZ R Y := by
  rw [unitZ,← allEquiv_pullH,pullH_constClass]
  rfl

lemma readAbs_unit (f : C(Y, X)) :
    readAbs 1 f (fun _ => trivial) (unitZ R X) = constClass Y 1 := by
  rw [unitZ,readAbs_all,pullH_constClass]

lemma pullZH_cup {u v w : Zone Y}
    (q : u*v ≤ w) (f : C(Y, X))
    (hu : pre f r ≤ u) (hv : pre f s ≤ v) (hw : pre f t ≤ w)
    (h : i+j=k) (x : H R r i) (y : H R s j) :
    pullZH f hw (cupZH p h x y) = cupZH q h (pullZH f hu x) (pullZH f hv y) :=
  (cupZ_pull p q f hu hv hw).H h x y

variable {r' s' t' : Zone X}

lemma relaxH_cup_gen (q : r'*s' ≤ t')
    (hr : r ≤ r') (hs : s ≤ s') (ht : t ≤ t')
    (h : i+j=k) (x : H R r i) (y : H R s j) :
    relaxH ht (cupZH p h x y) = cupZH q h (relaxH hr x) (relaxH hs y) :=
  pullZH_cup p q (.id X) hr hs ht h x y

lemma relaxH_cup (ht : t ≤ t') (h : i+j=k) (x : H R r i) (y : H R s j) :
    relaxH ht (cupZH p h x y) = cupZH (p.trans ht) h x y := by
  rw [relaxH_cup_gen p (p.trans ht) le_rfl le_rfl ht,relaxH_id,relaxH_id]

lemma cup_relaxH_left (hr : r' ≤ r)
    (h : i+j=k) (x : H R r' i) (y : H R s j) :
    cupZH p h (relaxH hr x) y = cupZH ((mul_le_mul_left hr _).trans p) h x y := by
  have e := relaxH_cup_gen ((mul_le_mul_left hr _).trans p) p hr le_rfl le_rfl h x y
  rw [relaxH_id,relaxH_id] at e
  exact e.symm

lemma cup_relaxH_right (hs : s' ≤ s)
    (h : i+j=k) (x : H R r i) (y : H R s' j) :
    cupZH p h x (relaxH hs y) = cupZH ((mul_le_mul_right hs _).trans p) h x y := by
  have e := relaxH_cup_gen ((mul_le_mul_right hs _).trans p) p le_rfl hs le_rfl h x y
  rw [relaxH_id,relaxH_id] at e
  exact e.symm

/-! ### Comparison -/

lemma readAbs_cup (f : C(Y, X))
    (hr : ∀ y, f y ∈ r.dom) (hs : ∀ y, f y ∈ s.dom) (ht : ∀ y, f y ∈ t.dom)
    (h : i+j=k) (x : H R r i) (y : H R s j) :
    readAbs t f ht (cupZH p h x y) =
      cupH h (readAbs r f hr x) (readAbs s f hs y) := by
  apply allEquiv.injective
  rw [allEquiv_readAbs,allEquiv_cupH,allEquiv_readAbs,allEquiv_readAbs]
  exact pullZH_cup ..

variable (u : C(Z, Y))

lemma cupZ_allPull :
    (cupZ R (one_mul_le 1)).Maps (cupZ R (one_mul_le 1))
      (pullZ u (preOne u)) (pullZ u (preOne u)) (pullZ u (preOne u)) :=
  cupZ_pull _ _ _ _ _ _

lemma toAllRel_pair :
    (relCupRightMul u R).Maps (cupZ_allPull u).relRight
      (toAll R Y) (toAllRel u) (toAllRel u) :=
  (cup_pull (AddMonoidHom.mul : R →+ R →+ R) u).maps_relRight
    (cupZ_allPull u) cupZ_toAll cupZ_toAll (pull_toAll u) (pull_toAll u) (pull_toAll u)

section

variable (f : C(Y, X))
  (hr : ∀ y, f y ∈ r.dom) (hs : ∀ y, f y ∈ s.dom) (ht : ∀ y, f y ∈ t.dom)
  (bs : ∀ z, f (u z) ∈ s.bd) (bt : ∀ z, f (u z) ∈ t.bd)

lemma readLift_pair :
    (cupZ R p).Maps (cupZ_allPull u).relRight
      (pullZ f (pre_to_one hr)) (readLift s u f hs bs) (readLift t u f ht bt) := by
  intro _ _ _ h x y
  ext
  · rw [fst_readLift,Pairing.Maps.fst_relRight,fst_readLift]
    exact cupZ_pull p _ f _ _ _ h x y
  · simp

lemma readRel_cup (h : i+j=k) (x : H R r i) (y : H R s j) :
    readRel t u f ht bt (cupZH p h x y) =
      relCupRightH h (readAbs r f hr x) (readRel s u f hs bs y) := by
  apply (relEquiv u).injective
  rw [relEquiv_readRel,cupZH_apply,(readLift_pair p u f hr hs ht bs bt).H,
      relCupRightH_apply,relEquiv_apply,(toAllRel_pair u).H,
      ← relEquiv_apply,relEquiv_readRel,← allEquiv_apply,allEquiv_readAbs,pullZH_apply]

end

lemma readRel_cup_left (f : C(Y, X))
    (hr : ∀ y, f y ∈ r.dom) (hs : ∀ y, f y ∈ s.dom) (ht : ∀ y, f y ∈ t.dom)
    (br : ∀ z, f (u z) ∈ r.bd) (bt : ∀ z, f (u z) ∈ t.bd)
    (h : i+j=k) (x : H R r i) (y : H R s j) :
    readRel t u f ht bt (cupZH p h x y) =
      relCupLeftH h (readRel r u f hr br x) (readAbs s f hs y) := by
  rw [cupZH_comm,map_zsmul,relCupLeftH_comm,readRel_cup _ u f hs hr ht br bt]

end OAI.NumberTheory.Transcendence.Betti.Zone
