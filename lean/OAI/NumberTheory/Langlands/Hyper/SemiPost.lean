module

public import OAI.NumberTheory.Langlands.Hyper.Semi
public import OAI.NumberTheory.Langlands.Hyper.Extn.Boundary
public import OAI.NumberTheory.Langlands.Hyper.CupMap

/-!
# Extension of scalars in hypercohomology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k K K' : Type} [Field k] [Field K] [Field K']
  {σ : k →+* K} {τ : K →+* K'} {υ : k →+* K'}

open CategoryTheory

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {L : Sys k C} {M : Sys K C} {N : Sys K' C}
  {V : Coeff k C} {W Z : Coeff K C} {m n : ℤ}

namespace H

variable [CharZero k]

lemma exists_semi (J : GrothendieckTopology C) (u : Origin σ L M) (f : Semi σ V W m) :
    ∃ F : H J L V →ₛₗ[σ] H J M W,
      ∀ R S a, u.Over R S a → ∀ n (g : Cycle R.toCoeff V n) (h : Cycle S.toCoeff W (m+n)),
        (∀ X x, h.app X (a.app X x) = f.app X (g.app X x)) →
          F (roof R g) = roof S h := by
  choose S i hi ei using u.exists_over (J := J)
  choose G e using fun R n (g : Cycle R.toCoeff V n) => (ei R).thru (f.comp g.semi)
  change ∀ R n g X x, (G R n g).app X ((i R).app X x) = f.app X (g.app X x) at e
  let gLift R n : Cycle R.toCoeff V n →ₛₗ[σ] Cycle (S R).toCoeff W (m+n) :=
    { toFun := G R n
      map_add' := fun g h => Cycle.ext fun X => LinearMap.congr_fun
        ((ei R X).ext fun _ => by simp [e])
      map_smul' := fun r g => Cycle.ext fun X => LinearMap.congr_fun
        ((ei R X).ext fun _ => by simp [e]) }
  let F R n := Down.lower ((roof (S R)).comp (gLift R n))
  have val R T a (ha : u.Over R T a) n (g) (h : Cycle T.toCoeff W (m+n))
      (sq : ∀ X x, h.app X (a.app X x) = f.app X (g.app X x)) :
      F R n g = roof T h := by
    obtain ⟨b,hb⟩ := (ei R).thru a
    let c : (S R).Map T :=
      ⟨b, fun X => LinearMap.congr_fun (show T.ε.app X ∘ₗ b.app X = _ from
        (ei R X).ext fun _ => by rw [LinearMap.comp_apply, hb, ha, hi R])⟩
    have hg : h.pre b = G R n g :=
      Cycle.ext fun X => LinearMap.congr_fun ((ei R X).ext fun _ => by
        rw [Cycle.pre_app, LinearMap.comp_apply, hb, e, sq])
    change roof _ (G R n g) = _
    rw [← hg]
    exact roof_refine c h
  have rel R T (c : Res.Map T R) n g : F T n (g.pre c.hom) = F R n g :=
    val T (S R) ((i R).comp c.hom.semi)
      (fun X x => (hi R X _).trans (congrArg _ (c.over X x))) n (g.pre c.hom)
      (G R n g) (fun X x => e R n g X _)
  exact ⟨Down.raise (lift F rel), fun R T a ha n g h e =>
    (lift_roof F rel R g).trans (val R T a ha n g h e)⟩

/-- Semilinear functoriality; requires the new source be the base change
of the old one (automatic in the absolute case). -/
def semi (u : Origin σ L M) (f : Semi σ V W m) : H J L V →ₛₗ[σ] H J M W :=
  (exists_semi J u f).choose

lemma semi_roof {u : Origin σ L M} (f : Semi σ V W m) {R : Res J L} {S : Res J M} {a}
    (ha : u.Over R S a) (g : Cycle R.toCoeff V n) {p} (h : Cycle S.toCoeff W p)
    (hp : m+n = p) (sq : ∀ X x, h.app X (a.app X x) = f.app X (g.app X x)) :
    semi u f (roof R g) = roof S h := by
  subst p
  exact (exists_semi J u f).choose_spec _ _ _ ha _ g h sq

lemma semi_rep (u : Origin σ L M) (f : Semi σ V W m)
    (R : Res J L) (g : Cycle R.toCoeff V n) :
    ∃ S a, u.Over R S a ∧ ∃ h : Cycle S.toCoeff W (m+n),
      (∀ X x, h.app X (a.app X x) = f.app X (g.app X x)) ∧ semi u f (roof R g) = roof S h := by
  obtain ⟨S,a,ha,ea⟩ := u.exists_over R
  obtain ⟨h,e⟩ := ea.thru (f.comp g.semi)
  exact ⟨S,a,ha,h,e,semi_roof f ha g h rfl e⟩

lemma degree_semi (u : Origin σ L M) (f : Semi σ V W m) :
    (gr J L V).SDegree (gr J M W) m (semi u f) := by
  apply Grade.SDegree.of_lower
  intro t x
  induction x using H.induction with
  | roof R n g =>
    obtain ⟨S,_,_,h,_,e⟩ := semi_rep u f R g
    change (gr J M W).scale _ (semi u f _) = σ _ • semi u f _
    rw [homog_roof R g, LinearMap.map_smulₛₗ, e, homog_roof S h, zpow_add₀ (Units.ne_zero _),
      mul_smul, map_zpow₀, map_zpow₀, coe_umap]
  | add _ _ hx hy => simp only [map_add, hx, hy, smul_add]

lemma semi_semi [CharZero K] [RingHomCompTriple σ τ υ] {W' : Coeff K' C}
    (u : Origin σ L M) (v : Origin τ M N) (f : Semi σ V W n) (g : Semi τ W W' m)
    (w : Origin υ L N) {p} (h : Semi υ V W' p)
    (e : m+n = p)
    (src : ∀ X x, w.app X x = v.app X (u.app X x))
    (tgt : ∀ X x, h.app X x = g.app X (f.app X x)) (x : H J L V) :
    semi v g (semi u f x) = semi w h x := by
  induction x using H.induction with
  | add _ _ h g => simp only [map_add,h,g]
  | roof R q a =>
    obtain ⟨S,i,hi,b,hb,e₁⟩ := semi_rep u f R a
    obtain ⟨T,j,hj,c,hc,e₂⟩ := semi_rep v g S b
    have e₃ : w.Over R T (j.comp i) :=
      fun X x => (hj _ _).trans (by rw [src, hi])
    rw [e₁, e₂, semi_roof h e₃ a c (by omega) (fun X x => (hc _ _).trans (by rw [tgt,hb]))]

lemma semi_eq_post {V' : Coeff k C} (u : Origin (.id k) L L) (f : Semi (.id k) V V' m)
    (hu : ∀ X x, u.app X x = x) (x : H J L V) : semi u f x = post f.cycle x := by
  induction x using H.induction with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | roof R _ g =>
    have e : u.Over R R (Cycle.id _).semi := fun X x => (hu _ _).symm
    rw [post_roof]
    exact semi_roof _ e _ _ rfl (fun _ _ => rfl)

lemma semi_cls (u : Origin σ L M) (f : Semi σ V W m)
    (g : Cycle (L.single 0) V n) {p} (h : Cycle (M.single 0) W p)
    (e : m+n = p) (sq : ∀ X x, h.app X (u.app X x) = f.app X (g.app X x)) :
    semi u f (cls J g) = cls J h :=
  semi_roof f (show u.Over (.trivial J L) (.trivial J M) u.toSemi from fun _ _ => rfl)
    g h e sq

lemma semi_post {V' : Coeff k C} (u : Origin σ L M) {s t}
    (f : Cycle V V' n) (g : Semi σ V' W m) (a : Semi σ V Z s) (b : Cycle Z W t)
    (e : m+n = t+s) (sq : ∀ X x, b.app X (a.app X x) = g.app X (f.app X x))
    (x : H J L V) : semi u g (post f x) = post b (semi u a x) := by
  induction x using H.induction with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | roof R _ h =>
    obtain ⟨S,i,hi,c,hc,w⟩ := semi_rep u a R h
    rw [post_roof, w, post_roof]
    exact semi_roof g hi _ _ (by omega) (fun _ _ => by simp [hc,sq])

end H

def Origin.lower (u : Origin σ L M) : L.Hom (M.narrow σ) :=
  (narrowSingle ..).pre u.toSemi.lower

namespace H

variable [CharZero k]

lemma narrow_semi (u : Origin σ L M) (f : Semi σ V W m) (x : H J L V) :
    pre u.lower (narrow σ (semi u f x)) = post f.lower x := by
  induction x using H.induction with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | roof R n g =>
    obtain ⟨S,i,hi,h,hh,w⟩ := semi_rep u f R g
    have e : Over u.lower R (S.narrow σ) i.lower := hi
    rw [w, narrow_roof, pre_roof e, post_roof]
    exact roof_congr rfl hh

lemma semi_injective (u : Origin σ L M) (f : Semi σ V W m)
    (hf : Function.Injective (post (J := J) (L := L) f.lower)) :
    Function.Injective (semi (J := J) u f) := fun _ _ h => hf (by
  rw [← narrow_semi u, ← narrow_semi u, h])

end H

def semiSingle (σ : k →+* K) [CharZero k]
    (f : ∀ X, L.obj X →ₛₗ[σ] M.obj X)
    (nat : ∀ {X Y : C} (u : X ⟶ Y) x, M.res u (f Y x) = f X (L.res u x))
    (i : ℤ) : Semi σ (L.single i) (M.single i) 0 where
  app := f
  natural := nat
  degree X := .of_scale fun t x => by
    change (umap σ t : K)^i • f X x = f X ((t:k)^i • x)
    rw [LinearMap.map_smulₛₗ, coe_umap, map_zpow₀]
  comm _ _ := (map_zero _).symm

def semiScalar (σ : k →+* K) : ULift.{1} k →ₛₗ[σ] ULift.{1} K where
  toFun a := ⟨σ a.down⟩
  map_add' _ _ := ULift.ext _ _ (map_add σ _ _)
  map_smul' _ _ := ULift.ext _ _ (map_mul σ _ _)

lemma expands_semiScalar : Expands (semiScalar σ) where
  thru f := by
    refine ⟨ULift.moduleEquiv.toLinearMap.smulRight (f ⟨1⟩), fun x => ?_⟩
    change σ x.down • f ⟨1⟩ = f x
    rw [← LinearMap.map_smulₛₗ]
    congr 1
    exact ULift.ext _ _ (mul_one _)
  induction x gen _ := by
    convert gen x.down ⟨1⟩
    exact ULift.ext _ _ (show _ = _ * σ 1 by simp)

variable [CharZero k]

def atScalars (σ : k →+* K) : Origin σ (scalars k C) (scalars K C) where
  toSemi := semiSingle (L := scalars k C) (M := scalars K C) σ
    (fun _ => semiScalar σ) (fun _ _ => rfl) 0
  full _ := expands_semiScalar (σ := σ)

lemma atScalars_app (X : C) : (atScalars σ).app X = semiScalar σ := rfl

end OAI.NumberTheory.Langlands.Hyper

/-! ## Compatibility with connecting classes -/

namespace OAI.NumberTheory.Langlands.Hyper

variable {k K K' : Type} [Field k] [Field K] [Field K']
  {σ : k →+* K} {τ : K →+* K'} {υ : k →+* K'}

open CategoryTheory

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {L : Sys k C} {M : Sys K C} {N : Sys K' C}
  {V : Coeff k C} {W Z : Coeff K C} {m n : ℤ}

abbrev Sys.SHom (σ : k →+* K) (A : Sys k C) (B : Sys K C) :=
  Semi σ (A.single 0) (B.single 0) 0

variable [CharZero k] {A E B : Sys k C} {A' E' B' : Sys K C}

lemma H.semi_pre_roof [CharZero K]
    (u : Origin σ L M) (f : Semi σ V W 0)
    (l : L.Hom B) (l' : M.Hom B') (b : Sys.SHom σ B B')
    (R : Res J B) (S : Res J B')
    (g : Cycle R.toCoeff V m) (g' : Cycle S.toCoeff W m)
    (a : Semi σ R.toCoeff S.toCoeff 0)
    (ha : ∀ X x, S.ε.app X (a.app X x) = b.app X (R.ε.app X x))
    (hb : ∀ X x, b.app X (l.app X x) = l'.app X (u.app X x))
    (sq : ∀ X x, g'.app X (a.app X x) = f.app X (g.app X x)) :
    semi u f (pre l (roof R g)) = pre l' (roof S g') := by
  obtain ⟨T,c,hc⟩ := exists_over l R
  obtain ⟨U,i,hi,ei⟩ := u.exists_over T
  obtain ⟨d,hd⟩ := ei.thru (m := 0) (a.comp c.semi)
  change ∀ X x, d.app X (i.app X x) = a.app X (c.app X x) at hd
  have h : Over l' U S d := by
    intro X x
    induction x using (ei X).induction with
    | gen => simp only [map_smul, hd, ha]; rw [hc, hi, hb]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  rw [pre_roof hc, pre_roof h]
  exact semi_roof f hi _ _ (zero_add _) (fun _ _ => by simp [hd,sq])

def ExtOne.semi (u : Origin σ L M) (a : Sys.SHom σ A A') :
    ExtOne J L A →ₛₗ[σ] ExtOne J M A' :=
  (H.semi u a).restrict fun _ hx => (H.degree_semi u a).pres hx

lemma ExtOne.val_semi (u : Origin σ L M) (a : Sys.SHom σ A A') (x : ExtOne J L A) :
    (semi u a x).val = H.semi u a x.val := rfl

lemma Extn.semi_boundary [CharZero K]
    (e : Extn J A E B) (e' : Extn J A' E' B') (u : Origin σ L M)
    (a : Sys.SHom σ A A') (r : Sys.SHom σ E E') (b : Sys.SHom σ B B')
    (hi : ∀ X x, r.app X (e.i.app X x) = e'.i.app X (a.app X x))
    (hp : ∀ X x, e'.p.app X (r.app X x) = b.app X (e.p.app X x))
    (l : L.Hom B) (l' : M.Hom B')
    (hb : ∀ X x, b.app X (l.app X x) = l'.app X (u.app X x)) :
    ExtOne.semi u a (e.boundary l) = e'.boundary l' := by
  let g X : e.cone.obj X →ₛₗ[σ] e'.cone.obj X :=
    { toFun x := (a.app X x.1, r.app X x.2)
      map_add' := fun _ _ => Prod.ext (map_add ..) (map_add ..)
      map_smul' := fun _ _ => Prod.ext ((a.app X).map_smulₛₗ ..) ((r.app X).map_smulₛₗ ..) }
  let s : Semi σ e.cone e'.cone 0 :=
    { app := g
      natural := fun v x => Prod.ext (a.natural v _) (r.natural v _)
      degree := fun X => .of_scale fun t x => by
        rw [cone_scale, cone_scale]
        simp [g]
      comm := fun X x => by
        rw [two.d,two.d]
        exact Prod.ext (map_zero (a.app X)).symm (hi X x.1).symm }
  apply Subtype.ext
  rw [ExtOne.val_semi, boundary_val, boundary_val]
  exact H.semi_pre_roof u a l l' b _ _ _ _ s (fun X x => hp X x.2) hb (fun _ _ => rfl)

variable {D : Type 1} [SmallCategory D] {I : GrothendieckTopology D} {F : D ⥤ C}

def Semi.pull (F : D ⥤ C) (f : Semi σ V W m) : Semi σ (V.pull F) (W.pull F) m where
  app X := f.app (F.obj X)
  degree _ := f.degree _
  natural u := f.natural (F.map u)
  comm _ := f.comm _

def Origin.pull (F : D ⥤ C) (u : Origin σ L M) : Origin σ (L.pull F) (M.pull F) where
  toSemi := u.toSemi.pull F
  full _ := u.full _

lemma H.pull_semi (h : Lifts F I J) (u : Origin σ L M) (f : Semi σ V W m) (x : H J L V) :
    pull h (semi u f x) = semi (u.pull F) (f.pull F) (pull h x) := by
  induction x using H.induction with
  | roof R n g =>
    obtain ⟨S,i,hi,a,ha,w⟩ := semi_rep u f R g
    have e : (u.pull F).Over (R.pull h) (S.pull h) (i.pull F) := fun _ => hi _
    rw [w, pull_roof, pull_roof]
    exact (semi_roof _ e _ _ rfl (fun _ _ => ha _ _)).symm
  | add _ _ hx hy => simp only [map_add, hx, hy]

end OAI.NumberTheory.Langlands.Hyper

/-! ## Compatibility with products -/

namespace OAI.NumberTheory.Langlands.Hyper

variable {k K K' : Type} [Field k] [Field K] [Field K']
  {σ : k →+* K} {τ : K →+* K'} {υ : k →+* K'}

lemma umap_sign (σ : k →+* K) (i : ℤ) : umap σ ((-1)^i) = (-1)^i := by
  ext
  simp

section Algebra

variable {A : Type*} [Ring A] [Algebra K A]

instance : Ring (Down σ A) := inferInstanceAs (Ring A)

instance : Algebra k (Down σ A) :=
  Algebra.ofModule (fun r x y => smul_mul_assoc (σ r) (show A from x) y)
    (fun r x y => mul_smul_comm (σ r) (show A from x) y)

lemma Grade.narrow_bend (g : Grade K A) (σ : k →+* K) (i x) :
    (g.narrow σ).bend i x = g.bend i x := by
  change g.scale (umap σ _) _ = _
  rw [umap_sign]; rfl

abbrev Signed.narrow [CharZero k] (a : Signed K A) (σ : k →+* K) :
    Signed k (Down σ A) where
  toGrade := a.toGrade.narrow σ
  homog_one := Grade.narrow_weight a.homog_one
  mult t := a.mult (umap σ t)
  comm hx y := by
    rw [Grade.narrow_bend]
    exact a.comm (Grade.homog_narrow_iff.mp hx) y

abbrev DGA.narrow [CharZero k] (a : DGA K A) (σ : k →+* K) : DGA k (Down σ A) where
  toSigned := a.toSigned.narrow σ
  d := (Down.map σ a.d : _)
  degree_d := a.degree_d.narrow
  dd := a.dd
  leibniz x y := by rw [Grade.narrow_bend]; exact a.leibniz x y

end Algebra

open CategoryTheory
open scoped TensorProduct

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {L : Sys k C} {M : Sys K C}

namespace Semi

variable {A B : Coeff k C} {V W : Coeff K C}

lemma bend (f : Semi σ A V 0) (X i x) :
    (V.gr X).bend i (f.app X x) = f.app X ((A.gr X).bend i x) := by
  simpa only [umap_sign, Grade.bend] using (f.degree X).scale ((-1)^i) x

variable [CharZero k]

def tensor (f : Semi σ A V 0) (g : Semi σ B W 0) :
    Semi σ (A.tensor B) (V.tensor W) 0 where
  app X := TensorProduct.map (f.app X) (g.app X)
  degree X := .of_scale fun t x => by
    induction x using TensorProduct.inductionOn with
    | tmul =>
      rw [Coeff.scale_tmul, TensorProduct.map_tmul, Coeff.scale_tmul,
        TensorProduct.map_tmul, (f.degree X).scale, (g.degree X).scale]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  natural _ x := by
    induction x using TensorProduct.inductionOn with
    | tmul =>
      rw [Coeff.res_tmul, TensorProduct.map_tmul, Coeff.res_tmul,
        TensorProduct.map_tmul, f.natural, g.natural]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  comm _ x := by
    induction x using TensorProduct.inductionOn with
    | tmul =>
      rw [Coeff.d_tmul, TensorProduct.map_tmul, Coeff.d_tmul,
        map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, f.comm, f.bend, g.comm]
    | add _ _ hx hy => simp only [map_add, hx, hy]

lemma tensor_tmul (f : Semi σ A V 0) (g : Semi σ B W 0) (X x y) :
    (f.tensor g).app X (x ⊗ₜ y) = f.app X x ⊗ₜ g.app X y :=
  TensorProduct.map_tmul ..

end Semi

lemma Origin.Over.tensor [CharZero k] {u : Origin σ L M} {R : Res J L} {S : Res J M} {a}
    {R' : ScalarRes k J} {S' : ScalarRes K J} {b}
    (ha : u.Over R S a) (hb : (atScalars σ).Over R' S' b) :
    u.Over (R.tensor R') (S.tensor S') (a.tensor b) := by
  intro X x
  induction x using TensorProduct.inductionOn with
  | tmul =>
    rw [Semi.tensor_tmul, Res.ε_tmul, Res.ε_tmul, ha, LinearMap.map_smulₛₗ]
    congr 1
    exact congrArg ULift.down (hb _ _)
  | add _ _ hx hy => simp only [map_add, hx, hy]

namespace CDGA

/-- Semilinear dga morphism. -/
structure SHom (σ : k →+* K) (V : CDGA k C) (W : CDGA K C)
    extends Semi σ V.coeff W.coeff 0 where
  one (X) : app X 1 = 1
  mul (X x y) : app X (x*y) = app X x * app X y

variable {V : CDGA k C} {W : CDGA K C} {V' : CDGA k C}

def Hom.semi (f : V.Hom V') : SHom (.id k) V V' where
  toSemi := f.cycle.semi
  one X := map_one (f.app X)
  mul X := map_mul (f.app X)

namespace SHom

def hom (f : SHom (.id k) V V') : V.Hom V' where
  app X :=
    { toAlgHom := AlgHom.ofLinearMap (f.app X) (f.one X) (f.mul X)
      degree := f.cycle.degree X
      commute' := f.comm X }
  natural := f.natural

def comp {Z : CDGA K' C} (g : SHom τ W Z) (f : SHom σ V W)
    [RingHomCompTriple σ τ υ] : SHom υ V Z where
  toSemi := g.toSemi.comp f.toSemi
  one X := (congrArg _ (f.one X)).trans (g.one X)
  mul X x y := (congrArg _ (f.mul X x y)).trans (g.mul X _ _)

open H

variable [CharZero k] (f : SHom σ V W)

lemma unit : semi (atScalars σ) f.toSemi (V.unit J) = W.unit J := by
  refine semi_cls _ _ V.one W.one rfl (fun X x => ?_)
  rw [V.one.app_scalars X x, V.one_app, LinearMap.map_smulₛₗ, f.one,
    W.one.app_scalars X ((atScalars σ).app X x), W.one_app]
  rfl

lemma cup (u : Origin σ L M) (x : H J L V.coeff) (y : AbsH J V.coeff) :
    semi u f.toSemi (V.cup x y) =
      W.cup (semi u f.toSemi x) (semi (atScalars σ) f.toSemi y) := by
  induction x using H.induction with
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply,hx,hy]
  | roof R m a =>
    induction y using H.induction with
    | add _ _ hx hy => simp only [map_add,hx,hy]
    | roof S n b =>
      obtain ⟨R',i,hi,a',ha,wa⟩ := semi_rep u f.toSemi R a
      obtain ⟨S',j,hj,b',hb,wb⟩ := semi_rep (atScalars σ) f.toSemi S b
      rw [wa, wb, cup_roof, cup_roof]
      refine semi_roof _ (hi.tensor hj) _ _ (by omega) (fun X x => ?_)
      induction x using TensorProduct.inductionOn with
      | tmul =>
        rw [Semi.tensor_tmul, pair_tmul, pair_tmul, ha, j.bend, hb, zero_add, f.mul]
      | add _ _ hx hy => simp only [map_add,hx,hy]

end SHom
end CDGA

namespace RingH

variable {V : CDGA k C} {W : CDGA K C} [CharZero k] (f : CDGA.SHom σ V W)

def semi : RingH J V →ₛₗ[σ] RingH J W :=
  ofH.toLinearMap.comp ((H.semi (atScalars σ) f.toSemi).comp ofH.symm.toLinearMap)

lemma semi_ofH (x : AbsH J V.coeff) : semi f (ofH x) =
    ofH (H.semi (atScalars σ) f.toSemi x) := rfl

lemma semi_post {V' : CDGA k C} (g : CDGA.SHom (.id k) V V') (x : RingH J V) :
    semi g x = post g.hom x :=
  congrArg ofH (H.semi_eq_post (atScalars _) g.toSemi (fun _ _ => rfl) (ofH.symm x))

variable [CharZero K]

lemma semi_one : semi (J := J) f 1 = 1 := congrArg ofH f.unit

lemma semi_mul (x y : RingH J V) : semi f (x*y) = semi f x * semi f y :=
  congrArg ofH (f.cup (atScalars σ) (ofH.symm x) (ofH.symm y))

lemma degree_semi : (signed J V).SDegree (signed J W).toGrade 0 (semi f) :=
  H.degree_semi (atScalars σ) f.toSemi

lemma semi_semi {Z : CDGA K' C} [RingHomCompTriple σ τ υ]
    (g : CDGA.SHom τ W Z) (h : CDGA.SHom υ V Z)
    (e : ∀ X x, h.app X x = g.app X (f.app X x)) (x : RingH J V) :
    semi g (semi f x) = semi h x := by
  refine congrArg ofH (H.semi_semi (atScalars _) (atScalars _) f.toSemi g.toSemi
    (atScalars υ) h.toSemi rfl (fun _ _ => ULift.ext _ _ ?_) e (ofH.symm x))
  change υ _ = τ (σ _)
  exact RingHomCompTriple.comp_apply.symm

end RingH

end OAI.NumberTheory.Langlands.Hyper
