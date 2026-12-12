module

public import OAI.NumberTheory.Transcendence.Geo.Topos.GodAction
public import OAI.NumberTheory.Transcendence.Geo.Topos.CxShConst

/-!
# Cupping with scalars

The scalar action by a constant ring (in degree zero) on a complex of
modules is a pairing, functorially in linear maps. In particular, for
complexes of sheaves of modules over a constant ring, this gives a cup
action of constant-coefficient cohomology. We also show that cupping with
a unit in shifted degree gives a degree-shifting isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Cx

section
variable {R : Type*} [Ring R] {X : Cx} [X.Scalar R]

/-- Scalar action as component maps. -/
def scalarPairF {i j k : ℤ} (_h : i+j=k) : (single 0 R).E i →+ X.E j →+ X.E k :=
  if w : j = k then
    w ▸ (biAdd (fun a b => single.val a • b)
      (by intros; rw [map_add, add_smul]) (by intros; rw [smul_add]) :
      (single 0 R).E i →+ X.E j →+ X.E j)
  else 0

@[simp] lemma scalarPairF_apply (j : ℤ) (a : (single 0 R).E 0) (b : X.E j) :
    scalarPairF (zero_add j) a b = single.val a • b := by
  rw [scalarPairF, dite_eq_left rfl]
  rfl
end

/-- Scalar action as a pairing of complexes. -/
def scalarPair (R : Type*) [Ring R] (X : Cx) [X.Scalar R] :
    Pairing (single 0 R) X X where
  f := scalarPairF
  leibniz {i j k i' j' k'} h hi hj hk a b := by
    by_cases h0 : i = 0
    · subst i
      obtain rfl : j = k := (zero_add _).symm.trans h
      obtain rfl : j' = k' := hj.symm.trans hk
      simp [Cx.d_smul]
    · rw [(single.subsingleton h0).elim a 0]
      simp

lemma Pairing.single_ext {A : Type*} [AddCommGroup A] {X : Cx} {Y : Cx}
    {n : ℤ} {P Q : Pairing (single n A) X Y}
    (h : ∀ j k (g : n+j=k) (a : A) (x : X.E j),
      P.f g (single.mk _ a) x = Q.f g (single.mk _ a) x) : P = Q := by
  ext i j k g a x
  by_cases e : i = n
  · subst i
    rw [← single.mk_val a]
    exact h _ _ _ _ _
  · rw [(single.subsingleton e).elim a 0]
    simp

section
variable {R : Type*} [Ring R] {X : Cx} [X.Scalar R]

@[simp] lemma scalarPair_apply (j : ℤ) (a : (single 0 R).E 0) (x : X.E j) :
    (scalarPair R X).f (zero_add j) a x = single.val a • x :=
  scalarPairF_apply ..

lemma scalarPair_mk (r : R) (j : ℤ) (x : X.E j) :
    (scalarPair R X).f (zero_add j) (single.mk 0 r) x = r • x := by simp

lemma scalarPair_ext {P : Pairing (single 0 R) X X}
    (h : ∀ r : R, ∀ j (x : X.E j), P.f (zero_add j) (single.mk 0 r) x = r • x) :
    P = scalarPair R X :=
  Pairing.single_ext fun j k g r x => by
    obtain rfl : j = k := by omega
    rw [scalarPair_mk, h]

lemma Hom.Linear.maps_scalarPair {Y : Cx} [Y.Scalar R] {f : X ⟶ₖ Y}
    (hf : f.Linear R) :
    (scalarPair R X).Maps (scalarPair R Y) (.id _) f f := by
  intro i j k h a x
  by_cases e : i = 0
  · subst i
    obtain rfl : j = k := by omega
    rw [scalarPair_apply, scalarPair_apply, hf.map_smul]
    rfl
  · rw [(single.subsingleton e).elim a 0]
    simp

variable (R X) in
lemma scalarPair_single (n : ℤ) (A : Type*) [AddCommGroup A] [Module R A] :
    scalarPair R (single n A) =
      single.pairing (zero_add n) (biAdd (· • ·) add_smul smul_add) :=
  (scalarPair_ext (fun _ _ _ => single.ext rfl)).symm

variable (R) in
lemma scalarPair_self : scalarPair R (single 0 R) = single.mul R :=
  scalarPair_single ..

lemma scalarPair_leftLinear : (scalarPair R X).LeftLinear R := by
  intro i j k h r a x
  by_cases e : i = 0
  · subst i
    obtain rfl : j = k := by omega
    simp [mul_smul]
  · rw [(single.subsingleton e).elim a 0]
    simp

lemma Pairing.LeftLinear.scalarPair_assoc {Y : Cx} {Z : Cx} [Z.Scalar R]
    {P : Pairing X Y Z} (h : P.LeftLinear R) :
    (scalarPair R X).Assoc P P (scalarPair R Z) := by
  intro i j k ij jk n a b c r x y
  by_cases e : i = 0
  · subst i
    obtain rfl : j = ij := by omega
    obtain rfl : jk = n := by omega
    rw [scalarPair_apply, scalarPair_apply, h]
  · rw [(single.subsingleton e).elim r 0]
    simp

variable (R X) in
lemma scalarPair_assoc :
    (single.mul R).Assoc (scalarPair R X) (scalarPair R X) (scalarPair R X) := by
  rw [← scalarPair_self]
  exact scalarPair_leftLinear.scalarPair_assoc

end

lemma scalarPair_bilinear (R : Type*) [CommRing R] (X : Cx) [X.Scalar R] :
    (scalarPair R X).Bilinear R := by
  refine ⟨scalarPair_leftLinear, ?_⟩
  intro i j k h r a x
  by_cases e : i = 0
  · subst i
    obtain rfl : j = k := by omega
    rw [scalarPair_apply, scalarPair_apply, smul_comm]
  · rw [(single.subsingleton e).elim a 0]
    simp

end Cx

lemma Sheets.map₂_from_const {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {X : Type*}
    {f : ∀ p, X → A p → B p}
    (h : ∀ x, a.Map b (fun p => f p x)) : (const S X).Map₂ a b f := by
  intro U s t hs ht
  refine b.locality (fun p y => ?_)
  obtain ⟨V,z,i,w,x,hx⟩ := hs p y
  refine ⟨V,z,i,w, ?_⟩
  refine Eq.mp ?_ (h x (ht.res i))
  congr 1
  funext q u
  exact congrArg (fun r => f q r _) (congrFun (congrFun hx q) u).symm

namespace CxSh

variable {S : Site} {T : Site}

/-- Scalar action as a pairing of complexes of sheaves. -/
def scalarPair (R : Type*) [Ring R] (X : CxSh S) [X.Scalar R] :
    Pairing (const S (Cx.single 0 R)) X X where
  app p := Cx.scalarPair R (X.stalk p)
  map {i j k} h := by
    refine Sheets.map₂_from_const (X := (Cx.single 0 R).E i) ?_
    intro a
    by_cases e : i = 0
    · subst i
      obtain rfl : j = k := by omega
      refine Eq.mp ?_ ((X.sheets j).map_scalar (Cx.single.val a))
      congr 1
      funext p y
      exact (Cx.scalarPair_apply _ _ _).symm
    · rw [(Cx.single.subsingleton e).elim a 0]
      simp
      exact fun _ _ _ => (X.sheets k).good_zero _

section
variable (R : Type*) [Ring R] (X : CxSh S) [X.Scalar R]

lemma scalarPair_app (p : S.pt) :
    (scalarPair R X).app p = Cx.scalarPair R (X.stalk p) := rfl

lemma scalarPair_ext (P : Pairing (const S (Cx.single 0 R)) X X)
    (h : ∀ p (r : R) j (x : (X.stalk p).E j),
      (P.app p).f (zero_add j) (Cx.single.mk 0 r) x = r • x) :
    P = scalarPair R X :=
  Pairing.ext fun p => Cx.scalarPair_ext (h p)

lemma scalarPair_const (K : Cx) [K.Scalar R] :
    scalarPair R (const S K) = Pairing.const S (Cx.scalarPair R K) := rfl

lemma scalarPair_self :
    scalarPair R (const S (Cx.single 0 R)) = Pairing.const S (Cx.single.mul R) := by
  rw [scalarPair_const, Cx.scalarPair_self]

lemma scalarPair_leftLinear : (scalarPair R X).LeftLinear R :=
  fun _ => Cx.scalarPair_leftLinear

lemma scalarPair_assoc :
    (Pairing.const S (Cx.single.mul R)).Assoc
      (scalarPair R X) (scalarPair R X) (scalarPair R X) :=
  fun _ => Cx.scalarPair_assoc ..

variable {R X}

lemma Pairing.LeftLinear.scalarPair_assoc {Y : CxSh S} {Z : CxSh S} [Z.Scalar R]
    {P : Pairing X Y Z} (h : P.LeftLinear R) :
    (scalarPair R X).Assoc P P (scalarPair R Z) :=
  fun p => (h p).scalarPair_assoc

lemma Arrow.Linear.maps_scalarPair {Y : CxSh T} [Y.Scalar R] {f : X.Arrow Y}
    (hf : f.Linear R) :
    (scalarPair R X).MapsArrow (scalarPair R Y) (.const f.base (.id _)) f f :=
  ⟨rfl,rfl,fun p => (hf p).maps_scalarPair⟩

lemma Hom.Linear.maps_scalarPair {Y : CxSh S} [Y.Scalar R] {f : X.Hom Y}
    (hf : f.Linear R) :
    (scalarPair R X).Maps (scalarPair R Y) (.id _) f f :=
  fun p => (hf p).maps_scalarPair

end

lemma scalarPair_bilinear (R : Type*) [CommRing R] (X : CxSh S) [X.Scalar R] :
    (scalarPair R X).Bilinear R :=
  fun _ => Cx.scalarPair_bilinear ..


/-! ## Constants -/

section

/-- Unit of the constant/global adjunction (defeq `Betti.coeffSection`). -/
def constUnit (S : Site) (K : Cx) : K ⟶ₖ (const S K).globalCx :=
  toSection _ _ (fun _ _ => .id _) (fun _ x _ _ _ => Sheets.global_const S x _)

/-- Constants as cochains (defeq `Betti.coeffUnit`). -/
def constRUnit (S : Site) (K : Cx) : K ⟶ₖ (const S K).Rsections :=
  (const S K).intoRsections.comp (constUnit S K)

variable {K : Cx} {L : Cx} {M : Cx}

lemma constUnit_linear (R : Type*) [Ring R] [K.Scalar R] :
    (constUnit S K).Linear R :=
  fun _ _ _ => section_ext fun _ _ => rfl

lemma constRUnit_linear (R : Type*) [Ring R] [K.Scalar R] :
    (constRUnit S K).Linear R :=
  (intoRsections_linear _).comp (constUnit_linear R)

lemma constRUnit_arrow (f : Geom T S) (a : K ⟶ₖ L) :
    (Arrow.const f a).rg.comp (constRUnit S K) = (constRUnit T L).comp a := by
  rw [constRUnit, ← Cx.Hom.comp_assoc, ← Arrow.intoRsections]
  rfl

lemma constRUnit_hom (S : Site) (a : K ⟶ₖ L) :
    (Hom.const S a).rg.comp (constRUnit S K) = (constRUnit S L).comp a := by
  rw [← Hom.rg_arrow, Hom.const_arrow, constRUnit_arrow]

lemma Pairing.maps_constUnit (S : Site) (P : Cx.Pairing K L M) :
    P.Maps (const S P).global (constUnit S K) (constUnit S L) (constUnit S M) :=
  fun _ _ _ _ _ _ => rfl

lemma Pairing.maps_constRUnit (S : Site) (P : Cx.Pairing K L M) :
    P.Maps (const S P).rg (constRUnit S K) (constRUnit S L) (constRUnit S M) :=
  (const S P).maps_intoRsections.comp (maps_constUnit S P)

end

/-- A weighted constant: in degree i, with values in a singleton complex. -/
def weighted (S : Site) (i : ℤ) {A : Type*} [AddCommGroup A] :
    A →+ (const S (Cx.single i A)).Rsections.H i :=
  ((constRUnit S (Cx.single i A)).H i).comp (Cx.single.HEquiv i A).symm.toAddMonoidHom

section
variable (S)
variable {A : Type*} [AddCommGroup A]

lemma weighted_eq (i : ℤ) (x : A) :
    weighted S i x = (constRUnit S _).H i ((Cx.single.HEquiv i A).symm x) := rfl

lemma weighted_cl (i : ℤ) (x : A) :
    weighted S i x =
      (const S _).Rsections.cl ((constRUnit S _).f i (Cx.single.mk i x)) :=
  (constRUnit S _).H_cl (Cx.single.cycle _)

lemma weighted_smul (i : ℤ) {R : Type*} [Ring R] [Module R A] (r : R) (x : A) :
    weighted S i (r • x) = r • weighted S i x := by
  have e : (Cx.single.HEquiv i A).symm (r • x) = r • (Cx.single.HEquiv i A).symm x :=
    (Cx.single.HEquiv i A).injective (by simp)
  rw [weighted_eq, weighted_eq, e]
  exact (constRUnit_linear R).H_smul _ _

lemma weighted_pull (f : Geom T S) (i : ℤ) (x : A) :
    (Arrow.const f (.id _)).rg.H i (weighted S i x) = weighted T i x := by
  rw [weighted_eq, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, constRUnit_arrow, Cx.Hom.comp_id]
  rfl
end

section
variable (R : Type*) [Ring R] (X : CxSh S) [X.Scalar R]

lemma scalarPair_actsLeft (r : R) :
    (scalarPair R X).ActsLeft (U := Sh.const S Unit)
      ((constUnit S _).f 0 (Cx.single.mk 0 r)) (X.smulMap r) :=
  fun _ _ _ _ => Cx.scalarPair_mk ..

lemma scalarPair_god :
    (scalarPair R X).god.pre (const S _).augment (.id _) = scalarPair R X.god := by
  refine scalarPair_ext _ _ _ (fun p r j x => ?_)
  have h := (scalarPair_actsLeft R X r).god
  rw [god_smulMap] at h
  exact h p () j x

lemma scalarPair_cochain (r : R) (j : ℤ) (x : X.Rsections.E j) :
    (scalarPair R X).rg.f (zero_add j)
      ((constRUnit S _).f 0 (Cx.single.mk 0 r)) x = r • x := by
  have h := (scalarPair_actsLeft R X r).god
  rw [god_smulMap] at h
  exact h.onSection x

lemma scalarPair_weighted (r : R) (j : ℤ) (x : X.Rsections.H j) :
    (scalarPair R X).rg.H (zero_add j) (weighted S 0 r) x = r • x := by
  obtain ⟨y,hy,rfl⟩ := Cx.cl_surj x
  rw [weighted_cl, Cx.Pairing.H_cl _ _ ((Cx.single.cycle _).map _) hy,
    scalarPair_cochain, Cx.cl_smul _ hy]

end

/-! ## Weighted shifts

The shorthand `weightPair` is the multiplication with weights (singleton
degrees) adding.
-/

section
variable {i j k : ℤ} (S : Site) (R : Type*) [Ring R]

def weightPair (h : i+j=k) :
    Pairing (const S (Cx.single i R)) (const S (Cx.single j R)) (const S (Cx.single k R)) :=
  .const S (Cx.single.pairing h (Cx.biAdd (· * ·) add_mul mul_add))

lemma weightPair_zeroLeft (j : ℤ) :
    weightPair S R (zero_add j) = scalarPair R (const S (Cx.single j R)) := by
  rw [scalarPair_const, Cx.scalarPair_single]
  rfl

lemma weightPair_assoc {ij jk n : ℤ} (h : i+j=ij) (g : j+k=jk)
    (t : ij+k=n) (l : i+jk=n) :
    (weightPair S R h).Assoc (weightPair S R t) (weightPair S R g) (weightPair S R l) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Cx.single.ext (mul_assoc ..)

lemma weightPair_weighted (h : i+j=k) (x y : R) :
    (weightPair S R h).rg.H h (weighted S i x) (weighted S j y) = weighted S k (x*y) := by
  rw [weightPair, weighted_eq, weighted_eq, ← (Pairing.maps_constRUnit ..).H]
  rw [Cx.single.HEquiv_symm_apply, Cx.single.HEquiv_symm_apply,
    Cx.Pairing.H_cl _ _ (Cx.single.cycle _) (Cx.single.cycle _)]
  rfl

lemma weightPair_one (i m : ℤ) (x : (const S (Cx.single i R)).Rsections.H m) :
    (weightPair S R (add_zero i)).rg.H (add_zero m) x (weighted S 0 1) = x := by
  have h : (weightPair S R (add_zero i)).ActsRight (U := Sh.const S Unit)
      ((constUnit S _).f 0 (Cx.single.mk 0 1)) (.id _) :=
    fun _ _ _ _ => Cx.single.ext (mul_one _)
  obtain ⟨y,hy,rfl⟩ := Cx.cl_surj x
  rw [weighted_cl, Cx.Pairing.H_cl _ _ hy ((Cx.single.cycle _).map _)]
  congr 1
  exact (h.onCochains y).trans (by rw [Hom.onCochains_id]; rfl)

lemma weightPair_cancel {l m n : ℤ} (h : i+j=k) (g : k+l=i) (u : m+j=n) (v : n+l=m)
    (x : (const S (Cx.single i R)).Rsections.H m) :
    (weightPair S R g).rg.H v
      ((weightPair S R h).rg.H u x (weighted S j 1)) (weighted S l 1) = x := by
  have e : j+l=0 := by omega
  rw [(weightPair_assoc S R h e g (add_zero i)).rg.H u e, weightPair_weighted, one_mul]
  exact weightPair_one S R i m x

lemma weightPair_bijective {m n : ℤ} (h : i+j=k) (u : m+j=n) :
    Function.Bijective
      (fun x => (weightPair S R h).rg.H u x (weighted S j 1)) := by
  have g : k + (-j) = i := by omega
  have v : n + (-j) = m := by omega
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun x => (weightPair S R g).rg.H v x (weighted S (-j) 1),
      weightPair_cancel S R h g u v, weightPair_cancel S R g h v u⟩

lemma scalarPair_bijective (h : i+j=k) :
    Function.Bijective
      (fun x => (scalarPair R (const S (Cx.single j R))).rg.H h x (weighted S j 1)) := by
  rw [← weightPair_zeroLeft]
  exact weightPair_bijective ..

end

end CxSh
end OAI.NumberTheory.Transcendence
