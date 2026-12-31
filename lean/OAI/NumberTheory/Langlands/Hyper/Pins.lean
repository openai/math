module

public import OAI.NumberTheory.Langlands.Hyper.SemiPost
public import OAI.NumberTheory.Langlands.Hyper.Voice
import OAI.NumberTheory.Langlands.Hyper.Acyclic

/-!
# Relative classes by pinned lifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  {D : Type 1} [SmallCategory D] {I : GrothendieckTopology D} {F : D ⥤ C}
  {K : Type} [Field K] {σ : k →+* K} {L' : Sys K C}

/-- A subsystem to quotient by. -/
structure Net (L : Sys k C) where
  sub (X) : Submodule k (L.obj X)
  res {X Y} (u : X ⟶ Y) {x} : x ∈ sub Y → L.res u x ∈ sub X

namespace Net

variable (W : Net L)

def q : Sys k C where
  obj X := L.obj X ⧸ W.sub X
  res u := Submodule.mapQ _ _ (L.res u) (fun _ => W.res u)
  res_id X := by
    apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H x => exact congrArg (W.sub X).mkQ (LinearMap.congr_fun (L.res_id X) x)
  res_comp u v x := by
    induction x using Submodule.Quotient.induction_on with
    | H x => exact congrArg (W.sub _).mkQ (L.res_comp u v x)

def proj : L.Hom W.q :=
  Sys.Hom.mk (fun X => (W.sub X).mkQ) (fun _ _ => rfl)

lemma onto (X) : Function.Surjective (W.proj.app X) := (W.sub X).mkQ_surjective

lemma zero (X x) : W.proj.app X x = 0 ↔ x ∈ W.sub X :=
  Submodule.Quotient.mk_eq_zero ..

def map {M : Sys k C} (Z : Net M) (f : L.Hom M)
    (h : ∀ X, ∀ x ∈ W.sub X, f.app X x ∈ Z.sub X) : W.q.Hom Z.q :=
  Sys.Hom.mk (fun X => Submodule.mapQ _ _ (f.app X) (fun _ => h X _)) (by
    intro X Y u y
    obtain ⟨y,rfl⟩ := W.onto _ y
    exact congrArg (Z.proj.app X) (f.natural u y))

def smap [CharZero k] (Z : Net L') (f : Sys.SHom σ L L')
    (h : ∀ X, ∀ x ∈ W.sub X, f.app X x ∈ Z.sub X) : Sys.SHom σ W.q Z.q :=
  semiSingle σ (fun X => Submodule.mapQ _ _ (f.app X) (fun _ => h X _)) (by
    intro X Y u y
    obtain ⟨y,rfl⟩ := W.onto _ y
    exact congrArg (Z.proj.app X) (f.natural u y)) 0

abbrev pull (F : D ⥤ C) : Net (L.pull F) where
  sub X := W.sub (F.obj X)
  res u := W.res (F.map u)

end Net

/-- Open of trivialization (support lies off this open).
No locality condition needed: a generator for the open, suffices. -/
structure Off (C : Type 1) [SmallCategory C] where
  ok : C → Prop
  res {X Y} (u : X ⟶ Y) : ok Y → ok X

namespace Off

variable (U V : Off C)

instance : LE (Off C) := ⟨fun U V => ∀ ⦃X⦄, U.ok X → V.ok X⟩

abbrev pull (F : D ⥤ C) : Off D where
  ok X := U.ok (F.obj X)
  res u := U.res (F.map u)

def openNet (k : Type) [Field k] : Net (scalars k C) where
  sub X :=
    { carrier := {x | ¬U.ok X → x = 0}
      zero_mem' _ := rfl
      add_mem' hx hy h := by rw [hx h, hy h, add_zero]
      smul_mem' _ _ hx h := by rw [hx h, smul_zero] }
  res u _ hx h := hx (mt (U.res u) h)

/-- Scalars modulo extension by zero from U. -/
abbrev rel (k : Type) [Field k] := (U.openNet k).q

def abs : (scalars k C).Hom (U.rel k) := (U.openNet k).proj

variable {U V}

def widen (h : U ≤ V) : (U.rel k).Hom (V.rel k) :=
  (U.openNet k).map (V.openNet k) (.id _) (fun _ _ hx hy => hx (fun hu => hy (h hu)))

lemma widen_app (h : U ≤ V) (X) (x) :
    (widen (k := k) h).app X (U.abs.app X x) = V.abs.app X x := rfl

lemma none {X} (h : U.ok X) (x : (U.rel k).obj X) : x = 0 := by
  obtain ⟨x,rfl⟩ := (U.openNet k).onto _ x
  exact ((U.openNet k).zero ..).mpr (fun n => (n h).elim)

variable (U) [CharZero k]

def change (σ : k →+* K) : Origin σ (U.rel k) (U.rel K) where
  toSemi := (U.openNet k).smap (U.openNet K) (atScalars σ).toSemi (fun _ _ hx h => by
    rw [hx h,map_zero])
  full X :=
    { thru := by
        intro Z _ _ f
        by_cases h : U.ok X
        · exact ⟨0, fun x => by rw [LinearMap.zero_apply,none h x,map_zero]⟩
        · obtain ⟨g,hg⟩ := expands_semiScalar.thru (f.comp (U.abs.app X))
          refine ⟨((U.openNet K).sub X).liftQ g (fun _ hx =>
            LinearMap.mem_ker.mpr (by rw [hx h,map_zero])), fun x => ?_⟩
          obtain ⟨x,rfl⟩ := (U.openNet k).onto _ x
          exact hg x
      induction x gen _ := by
        obtain ⟨x,rfl⟩ := (U.openNet K).onto _ x
        convert gen x.down (U.abs.app X (.up 1))
        change U.abs.app X x = x.down • U.abs.app X (semiScalar σ (.up 1))
        rw [← map_smul]
        exact congrArg _ (ULift.ext _ _ (show _ = _ * σ 1 by simp)) }

lemma change_abs (X x) :
    (U.change σ).app X (U.abs.app X x) = U.abs.app X (semiScalar σ x) := rfl

end Off

abbrev RelOne (J : GrothendieckTopology C) (U : Off C) (A : Sys k C) :=
  ExtOne J (U.rel k) A

namespace Extn

variable {A E B : Sys k C} {e : Extn J A E B}

/-- Pin a subspace of lifts meeting the kernel trivially. -/
structure Pin (e : Extn J A E B) extends Net E where
  apart (X x) : e.i.app X x ∈ sub X → x = 0

namespace Pin

variable (P : Pin e)

abbrev pull (p : Lifts F I J) : Pin (e.pull p) where
  toNet := P.toNet.pull F
  apart _ := P.apart _

def image : Net B where
  sub X := (P.sub X).map (e.p.app X)
  res u := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, P.res u hx, (e.p.natural u x).symm⟩

/-- Quotient simultaneously in the middle and right terms.
This lets us send any label with a pinned lift over U to relative cohomology.
(Equivalent to quotienting out that lift in the extension for the individual label:
map that exact sequence into this one, and use naturality.) -/
def push : Extn J A P.q P.image.q where
  i := P.proj.pre e.i
  p := P.map P.image e.p (fun _ _ hx => ⟨_,hx,rfl⟩)
  inj X := (injective_iff_map_eq_zero _).mpr fun x hx =>
    P.apart X x ((P.zero X (e.i.app X x)).mp hx)
  zero X x := by
    change P.image.proj.app X (e.p.app X (e.i.app X x)) = _
    rw [e.zero,map_zero]
  exact X x hx := by
    obtain ⟨x,rfl⟩ := P.onto _ x
    obtain ⟨y,hy,h⟩ := (P.image.zero X (e.p.app X x)).mp hx
    obtain ⟨z,hz⟩ := e.exact X (x-y) (by rw [map_sub,h,sub_self])
    refine ⟨z, ?_⟩
    change P.proj.app X (e.i.app X z) = _
    rw [hz,map_sub,(P.zero X y).mpr hy,sub_zero]
  surj x := by
    obtain ⟨x,rfl⟩ := P.image.onto _ x
    apply (e.surj x).mono
    rintro Y u ⟨y,h⟩
    exact ⟨P.proj.app Y y,congrArg (P.image.proj.app Y) h⟩

variable {U V : Off C} {x y : (scalars k C).Hom B}

def Has (U : Off C) (x : (scalars k C).Hom B) : Prop :=
  ∀ X, U.ok X → x.app X (.up 1) ∈ P.image.sub X

def mid (h : P.Has U x) : (U.rel k).Hom P.image.q :=
  (U.openNet k).map P.image x (fun X y hy => by
    by_cases hu : U.ok X
    · rw [x.app_scalars]
      exact (P.image.sub X).smul_mem _ (h X hu)
    · rw [hy hu,map_zero]
      exact Submodule.zero_mem _)

lemma mid_abs (h : P.Has U x) (X z) :
    (P.mid h).app X (U.abs.app X z) = P.image.proj.app X (x.app X z) := rfl

lemma Has.mono {P : Pin e} (h : P.Has V x) (u : U ≤ V) : P.Has U x :=
  fun X hx => h X (u hx)

variable [CharZero k]

def boundary (h : P.Has U x) : RelOne J U A :=
  P.push.boundary (P.mid h)

lemma boundary_abs (h : P.Has U x) :
    ExtOne.pre U.abs (P.boundary h) = e.boundary x := by
  unfold boundary
  rw [pre_boundary]
  have n := e.natural P.push (.id _) P.proj P.image.proj (fun _ _ => rfl)
    (fun _ _ => rfl) x
  exact n.symm.trans (Subtype.ext (H.post_id _))

lemma boundary_mono (u : U ≤ V) (h : P.Has V x) :
    ExtOne.pre (Off.widen u) (P.boundary h) = P.boundary (h.mono u) := by
  unfold boundary
  rw [pre_boundary]
  apply congrArg
  apply Cycle.ext
  intro X z
  obtain ⟨z,rfl⟩ := (U.openNet k).onto _ z
  rfl

lemma boundary_add {z} (he : x + y = z) (h : P.Has U x) (i : P.Has U y)
    (j : P.Has U z) :
    P.boundary j = P.boundary h + P.boundary i := by
  subst z
  unfold boundary
  rw [← map_add]
  apply congrArg
  apply Cycle.ext
  intro X z
  obtain ⟨z,rfl⟩ := (U.openNet k).onto _ z
  exact map_add (P.image.proj.app X) _ _

lemma boundary_smul (a : k) (he : a • x = y) (h : P.Has U x) (i : P.Has U y) :
    P.boundary i = a • P.boundary h := by
  subst y
  unfold boundary
  rw [← map_smul]
  apply congrArg
  apply Cycle.ext
  intro X z
  obtain ⟨z,rfl⟩ := (U.openNet k).onto _ z
  exact map_smul (P.image.proj.app X) _ _

lemma semi [CharZero K]
    {A' E' B' : Sys K C} {e' : Extn J A' E' B'}
    (P' : Pin e') (a : Sys.SHom σ A A') (r : Sys.SHom σ E E') (b : Sys.SHom σ B B')
    (hi : ∀ X t, r.app X (e.i.app X t) = e'.i.app X (a.app X t))
    (hp : ∀ X t, e'.p.app X (r.app X t) = b.app X (e.p.app X t))
    (hr : ∀ X, ∀ t ∈ P.sub X, r.app X t ∈ P'.sub X)
    {x'} (h : P.Has U x) (h' : P'.Has U x')
    (hx : ∀ X, b.app X (x.app X (.up 1)) = x'.app X (.up 1)) :
    ExtOne.semi (U.change σ) a (P.boundary h) = P'.boundary h' := by
  have hb : ∀ X, ∀ t ∈ P.image.sub X, b.app X t ∈ P'.image.sub X := by
    rintro X _ ⟨t,ht,rfl⟩
    exact ⟨_,hr X t ht,hp X t⟩
  apply P.push.semi_boundary P'.push _ a (P.smap P'.toNet r hr)
    (P.image.smap P'.image b hb) (fun X t => congrArg (P'.proj.app X) (hi X t))
  · intro X t
    obtain ⟨t,rfl⟩ := P.onto _ t
    exact congrArg (P'.image.proj.app X) (hp X t)
  · intro X t
    obtain ⟨s,rfl⟩ := (U.openNet k).onto _ t
    apply congrArg (P'.image.proj.app X)
    change b.app X (x.app X s) = x'.app X (semiScalar σ s)
    rw [x.app_scalars, x'.app_scalars, LinearMap.map_smulₛₗ,hx]
    rfl

lemma natural
    {A' E' B' : Sys k C} {e' : Extn J A' E' B'}
    (P' : Pin e') (a : A.Hom A') (r : E.Hom E') (b : B.Hom B')
    (hi : ∀ X t, r.app X (e.i.app X t) = e'.i.app X (a.app X t))
    (hp : ∀ X t, e'.p.app X (r.app X t) = b.app X (e.p.app X t))
    (hr : ∀ X, ∀ t ∈ P.sub X, r.app X t ∈ P'.sub X)
    {x'} (h : P.Has U x) (h' : P'.Has U x')
    (hx : ∀ X, b.app X (x.app X (.up 1)) = x'.app X (.up 1)) :
    ExtOne.post a (P.boundary h) = P'.boundary h' := by
  rw [← P.semi P' a.semi r.semi b.semi hi hp hr h h' hx]
  exact Subtype.ext (H.semi_eq_post (U.change (.id k)) a.semi (fun X t => by
    obtain ⟨t,rfl⟩ := (U.openNet k).onto _ t
    rfl) _).symm

omit [CharZero k] in
lemma Has.pull {P : Pin e} (p : Lifts F I J) (h : P.Has U x) :
    (P.pull p).Has (U.pull F) (x.pull F) := fun X => h (F.obj X)

lemma restrict (p : Lifts F I J) (h : P.Has U x) :
    ExtOne.restrict p (P.boundary h) = (P.pull p).boundary (h.pull p) :=
  P.push.restrict_boundary p _

end Pin

end Extn

end OAI.NumberTheory.Langlands.Hyper

/-! ## Vanishing by disjoint supports -/

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}

open scoped TensorProduct

def Off.Cover (J : GrothendieckTopology C) (U V : Off C) : Prop :=
  ∀ X, Loc J fun Y (_ : Y ⟶ X) => U.ok Y ∨ V.ok Y

variable {U V : Off C}

private lemma acyclic (h : Off.Cover J U V)
    (R : Res J (U.rel k)) (S : Res J (V.rel k)) :
    Acyclic J (R.toCoeff.tensor S.toCoeff) := by
  intro X x dx
  let T := R.toCoeff.tensor S.toCoeff
  refine DG.closed_tensor (R.dg X) (S.dg X) (P := fun x =>
    Loc J fun Y f => ∃ y, (T.dg Y).d y = T.res f x) x dx ?_ ?_ ?_
  · intro r s dr ds
    apply (h X).bind
    intro Y f hy
    rcases hy with hy|hy
    · refine (R.acyclic (R.res f r) (by rw [R.d_res,dr,map_zero]) (Off.none hy _)).mono ?_
      rintro Z g ⟨p,hp⟩
      refine ⟨p ⊗ₜ S.res (g ≫ f) s, ?_⟩
      rw [Coeff.d_tmul,hp,S.d_res,ds,map_zero,TensorProduct.tmul_zero,add_zero,
        Coeff.res_tmul,R.res_comp]
    · refine (S.acyclic (S.res f s) (by rw [S.d_res,ds,map_zero]) (Off.none hy _)).mono ?_
      rintro Z g ⟨p,hp⟩
      refine ⟨(R.dg Z).par (R.res (g ≫ f) r) ⊗ₜ p, ?_⟩
      have d : (R.dg Z).d ((R.dg Z).par (R.res (g ≫ f) r)) = 0 := by
        rw [← neg_eq_zero, ← DG.par_d, R.d_res,dr,map_zero,map_zero]
      rw [Coeff.d_tmul,d,hp,TensorProduct.zero_tmul,zero_add,Grade.bend_bend,
        Coeff.res_tmul,S.res_comp]
  · intro y
    exact .all fun _ f => ⟨T.res f y, T.d_res ..⟩
  · intro _ _ h₁ h₂
    refine (h₁.and h₂).mono ?_
    rintro _ _ ⟨⟨y,hy⟩,⟨z,hz⟩⟩
    exact ⟨y+z, by rw [map_add,hy,hz,map_add]⟩

namespace H

variable [CharZero k] {A B : Coeff k C}

lemma disjoint (h : Off.Cover J U V) (x : H J (U.rel k) A) (y : H J (V.rel k) B) :
    tensor (pre U.abs x) (pre V.abs y) = 0 := by
  induction x using H.induction with
  | add _ _ hx hy => simp [hx,hy]
  | roof R m f =>
    induction y using H.induction with
    | add _ _ hx hy => simp [hx,hy]
    | roof S n g =>
      obtain ⟨R',a,ha⟩ := exists_over U.abs R
      obtain ⟨S',b,hb⟩ := exists_over V.abs S
      have e : post (f.tensor g) (roof (R'.tensor S') (a.tensor b)) = 0 := by
        rw [(acyclic h R S).roof_zero,map_zero]
      rw [pre_roof ha,pre_roof hb,tensor_roof,← e,post_roof]
      apply roof_congr (show m+n = m+n+(0+0) by simp)
      intro X z
      induction z using TensorProduct.inductionOn with
      | add _ _ ha hb => rw [map_add,map_add,ha,hb]
      | tmul =>
        rw [Cycle.tensor_tmul,Cycle.comp_app,LinearMap.comp_apply,Cycle.tensor_zero_tmul,
          Cycle.tensor_tmul,b.bend]
        rfl

lemma mul_disjoint (h : Off.Cover J U V) {W : CDGA k C}
    (x : H J (U.rel k) W.coeff) (y : H J (V.rel k) W.coeff) :
    (RingH.ofH (pre U.abs x) : RingH J W) * RingH.ofH (pre V.abs y) = 0 := by
  rw [← RingH.ofH_cup,← cup_mu]
  change RingH.ofH (post W.mu (tensor _ _)) = _
  rw [disjoint h,map_zero,map_zero]

end H

end OAI.NumberTheory.Langlands.Hyper
