module

public import OAI.NumberTheory.Langlands.Hyper.Pre
import OAI.NumberTheory.Langlands.Hyper.Grade.Assemble
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-!
# Change of coefficients along a field homomorphism
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k K K' : Type} [Field k] [Field K] [Field K']
  {σ : k →+* K} {τ : K →+* K'} {υ : k →+* K'}

/-- Restriction of scalars. -/
def Down (_σ : k →+* K) (W : Type*) := W

section

variable {V W W' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module K W]
  [AddCommGroup W'] [Module K W']

instance : AddCommGroup (Down σ W) := inferInstanceAs (AddCommGroup W)

instance : Module k (Down σ W) := fast_instance% Module.compHom W σ

def Down.lower (f : V →ₛₗ[σ] W) : V →ₗ[k] Down σ W where
  toFun := f
  map_add' := map_add f
  map_smul' := f.map_smulₛₗ

def Down.raise (f : V →ₗ[k] Down σ W) : V →ₛₗ[σ] W where
  toFun := f
  map_add' := map_add f
  map_smul' := f.map_smul

def Down.val : Down σ W →ₛₗ[σ] W := Down.raise .id

def Down.map (σ : k →+* K) (f : W →ₗ[K] W') : Down σ W →ₗ[k] Down σ W' :=
  lower (f.comp val)

def umap (σ : k →+* K) : kˣ →* Kˣ := Units.map σ.toMonoidHom

@[simp] lemma coe_umap (t : kˣ) : (umap σ t : K) = σ t := rfl

namespace Grade

lemma narrow_weight {g : Grade K W} {i} {x} (hx : g.Homog i x) :
    Weight (fun t => Down.map σ (g.scale (umap σ t))) i x := by
  intro t
  change g.scale _ x = σ _ • x
  rw [hx, coe_umap, map_zpow₀]


def narrow (g : Grade K W) (σ : k →+* K) : Grade k (Down σ W) where
  scale t := Down.map σ (g.scale (umap σ t))
  spanning P hom add := g.spanning P (fun _ _ h => hom _ _ (narrow_weight h)) add

set_option backward.isDefEq.respectTransparency.types false in
lemma homog_narrow_iff [CharZero k] {g : Grade K W} {i x} :
    (g.narrow σ).Homog i x ↔ g.Homog i x := by
  refine ⟨fun h => ?_, narrow_weight⟩
  rw [← h.proj_self]
  clear h
  induction (show W from x) using g.induction with
  | homog j x hx =>
    have hx' : (g.narrow σ).Homog j x := narrow_weight hx
    rw [hx'.proj_eq]
    split
    · rwa [‹i = j›]
    · exact Weight.zero
  | add _ _ h g => erw [map_add]; exact h.add g

lemma Degree.narrow {g : Grade K W} {h : Grade K W'} {f : W →ₗ[K] W'} {m} (hf : g.Degree h m f) :
    (g.narrow σ).Degree (h.narrow σ) m (Down.map σ f) := by
  intro t x
  change h.scale _ (f _) = σ _ • f (g.scale _ _)
  erw [hf, coe_umap, map_zpow₀]

/-- Homogeneous semilinear map. -/
def SDegree (g : Grade k V) (h : Grade K W) (m : ℤ) (f : V →ₛₗ[σ] W) :=
  ∀ ⦃i x⦄, g.Homog i x → h.Homog (i+m) (f x)

namespace SDegree

variable {g : Grade k V} {h : Grade K W} {m : ℤ} {f : V →ₛₗ[σ] W}


lemma pres (hf : g.SDegree h 0 f) {i x} (hx : g.Homog i x) : h.Homog i (f x) := by
  simpa using hf hx

lemma lower (hf : g.SDegree h m f) : g.Degree (h.narrow σ) m (Down.lower f) :=
  degree_of_homog fun _ _ hx => narrow_weight (hf hx)

lemma of_lower [CharZero k] (hf : g.Degree (h.narrow σ) m (Down.lower f)) :
    g.SDegree h m f := fun _ _ hx => homog_narrow_iff.mp (hf.homog hx)

lemma scale (hf : g.SDegree h 0 f) (t : kˣ) (x : V) :
    h.scale (umap σ t) (f x) = f (g.scale t x) := hf.lower.eq t x

lemma of_scale [CharZero k]
    (hf : ∀ t x, h.scale (umap σ t) (f x) = f (g.scale t x)) : g.SDegree h 0 f :=
  of_lower (degree_zero_iff.mpr hf)

lemma of_pres (hf : ∀ i x, g.Homog i x → h.Homog i (f x)) : g.SDegree h 0 f :=
  fun _ _ h => by rw [add_zero]; exact hf _ _ h

end SDegree

end Grade

end

open CategoryTheory

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C} {L : Sys k C}
  {V : Coeff k C} {W : Coeff K C} {Z : Coeff K' C} {m n : ℤ}


abbrev Sys.narrow (M : Sys K C) (σ : k →+* K) : Sys k C where
  obj X := Down σ (M.obj X)
  res f := Down.map σ (M.res f)
  res_id X := by rw [M.res_id]; rfl
  res_comp := M.res_comp

abbrev Coeff.narrow (W : Coeff K C) (σ : k →+* K) : Coeff k C where
  toSys := W.toSys.narrow σ
  dg X :=
    { toGrade := (W.gr X).narrow σ
      d := Down.map (W := W.obj X) (W' := W.obj X) σ (W.dg X).d
      degree_d := (W.dg X).degree_d.narrow
      dd := (W.dg X).dd }
  degree_res f := (W.degree_res f).narrow
  d_res := W.d_res

def Cycle.narrow {W' : Coeff K C} (f : Cycle W W' m) (σ : k →+* K) :
    Cycle (W.narrow σ) (W'.narrow σ) m :=
  .mk (fun X => (Down.map σ (f.app X) : _)) f.natural (fun X => (f.degree X).narrow) f.comm

/-- A semilinear cycle. -/
structure Semi (σ : k →+* K) (V : Coeff k C) (W : Coeff K C) (m : ℤ) where
  app (X : C) : V.obj X →ₛₗ[σ] W.obj X
  natural {X Y : C} (u : X ⟶ Y) (x) : W.res u (app Y x) = app X (V.res u x)
  degree (X : C) : (V.gr X).SDegree (W.gr X) m (app X)
  comm (X : C) (x) : (W.dg X).d (app X x) = app X ((V.dg X).d x)

def Cycle.semi {V' : Coeff k C} (f : Cycle V V' m) : Semi (.id k) V V' m :=
  ⟨f.app, f.natural, fun X _ _ h => (f.degree X).homog h, f.comm⟩

namespace Semi

def lower (f : Semi σ V W m) : Cycle V (W.narrow σ) m :=
  .mk (fun X => (Down.lower (f.app X) : _)) f.natural (fun X => (f.degree X).lower) f.comm

def raise [CharZero k] (f : Cycle V (W.narrow σ) m) : Semi σ V W m :=
  ⟨fun X => Down.raise (f.app X), f.natural, fun X => .of_lower (f.degree X), f.comm⟩

def cycle {V' : Coeff k C} (f : Semi (.id k) V V' m) : Cycle V V' m :=
  .mk f.app f.natural (fun X => Grade.degree_of_homog fun _ _ h => f.degree X h) f.comm

def comp (f : Semi τ W Z m) (g : Semi σ V W n) {υ : k →+* K'}
    [RingHomCompTriple σ τ υ] : Semi υ V Z (m+n) where
  app X := (f.app X).comp (g.app X)
  natural _ _ := by simp only [LinearMap.comp_apply, f.natural, g.natural]
  degree X := fun i x h => by rw [show i+(m+n)=i+n+m by omega]; exact f.degree X (g.degree X h)
  comm _ _ := by simp only [LinearMap.comp_apply, f.comm, g.comm]

def cast (f : Semi σ V W m) (h : m = n) : Semi σ V W n :=
  { f with degree := h ▸ f.degree }

end Semi


def narrowSingle (σ : k →+* K) (M : Sys K C) (i : ℤ) :
    Cycle ((M.single i).narrow σ) ((M.narrow σ).single i) 0 :=
  .mk (fun _ => .id) (fun _ _ => rfl) (fun _ => Grade.degree_zero_iff.mpr fun t x => by
    change σ ((t : k)^i) • (show M.obj _ from x) = σ (t:k) ^ i • _
    rw [map_zpow₀]; rfl) fun _ _ => rfl

namespace Res

variable {M : Sys K C}

abbrev narrow (S : Res J M) (σ : k →+* K) : Res J (M.narrow σ) where
  toCoeff := S.toCoeff.narrow σ
  ε := (narrowSingle σ M 0).pre (S.ε.narrow σ)
  surj x := S.surj x
  acyclic x := S.acyclic x

end Res

namespace H

lemma addLift {A : Type*} [AddCommGroup A]
    (f : ∀ (R : Res J L) m, Cycle R.toCoeff V m →+ A)
    (h : ∀ R S (a : Res.Map S R) m g, f S m (g.pre a.hom) = f R m g) :
    ∃ F : H J L V →+ A, ∀ R m g, F (roof R g) = f R m g := by
  classical
  let F : Formal J L V →+ A := DirectSum.toAddMonoid fun i => f i.1 i.2
  have e (R : Res J L) m g : F (basi R g) = f R m g :=
    DirectSum.toAddMonoid_of (β := fun i : Res J L × ℤ => Cycle i.1.toCoeff V i.2)
      (fun i => f i.1 i.2) (R,m) g
  refine ⟨QuotientAddGroup.lift (rels J L V).toAddSubgroup F ?_, e⟩
  intro x hx
  change x ∈ rels J L V at hx
  suffices ∀ r : k, F (r • x) = 0 by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem _ h' =>
    change Rel _ at h'
    cases h' with
    | refine a g =>
      intro r
      rw [smul_sub, map_sub, ← map_smul, ← map_smul, e, e, sub_eq_zero]
      exact h _ _ a _ (r • g)
  | zero => simp
  | add _ _ _ _ hx hy => simp [smul_add, hx, hy]
  | smul _ _ _ hx => intro; rw [← mul_smul, hx]


variable {M : Sys K C}

lemma exists_narrow (σ : k →+* K) :
    ∃ F : H J M W →+ H J (M.narrow σ) (W.narrow σ),
      ∀ (S : Res J M) m (g : Cycle S.toCoeff W m),
      F (roof S g) = roof (S.narrow σ) (g.narrow σ) := by
  let f (S : Res J M) m : Cycle S.toCoeff W m →+ H J (M.narrow σ) (W.narrow σ) :=
    (roof (S.narrow σ) (m := m)).toAddMonoidHom.comp
      { toFun g := g.narrow σ
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  refine addLift f fun S T a m g => ?_
  let b : (T.narrow σ).Map (S.narrow σ) := ⟨a.hom.narrow σ, a.over⟩
  exact roof_refine b (g.narrow σ)

def narrow (σ : k →+* K) : H J M W →+ H J (M.narrow σ) (W.narrow σ) :=
  (exists_narrow σ).choose

lemma narrow_roof (S : Res J M) (g : Cycle S.toCoeff W m) :
    narrow σ (roof S g) = roof (S.narrow σ) (g.narrow σ) :=
  (exists_narrow σ).choose_spec _ _ _

end H

end OAI.NumberTheory.Langlands.Hyper

/-! ## Extending coefficients on resolutions -/

namespace OAI.NumberTheory.Langlands.Hyper

variable {k K K' : Type} [Field k] [Field K] [Field K']
  {σ : k →+* K} {τ : K →+* K'} {υ : k →+* K'}

section

variable {V W Z : Type 1} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

/-- Exhibits W as the extension of scalars of V. -/
structure Expands (i : V →ₛₗ[σ] W) : Prop where
  thru {Z : Type 1} [AddCommGroup Z] [Module K Z] (f : V →ₛₗ[σ] Z) :
    ∃ g : W →ₗ[K] Z, ∀ x, g (i x) = f x
  induction {P : W → Prop} (x : W) (gen : ∀ a : K, ∀ v, P (a • i v))
    (add : ∀ x y, P x → P y → P (x+y)) : P x
attribute [elab_as_elim] Expands.induction

open TensorProduct in
lemma exists_expands (σ : k →+* K) (V : Type 1) [AddCommGroup V] [Module k V] :
    ∃ (W : Type 1) (_ : AddCommGroup W) (_ : Module K W) (i : V →ₛₗ[σ] W), Expands i := by
  let := σ.toAlgebra
  let i : V →ₛₗ[σ] (K ⊗[k] V) :=
    { toFun := mk k K V 1
      map_add' := map_add _
      map_smul' := fun a x => by
        rw [map_smul, ← IsScalarTower.algebraMap_smul K a]
        rfl }
  refine ⟨_,_,_, i, ?_, ?_⟩
  · intro Z _ _ f
    let := Module.compHom Z σ
    let : IsScalarTower k K Z := ⟨fun a b z => by
      change (σ a * b) • z = _
      rw [mul_smul]; rfl⟩
    let g : V →ₗ[k] Z := Down.lower f
    exact ⟨g.liftBaseChange K, fun x => one_smul K (g x)⟩
  · intro P x gen add
    induction x with
    | tmul a x => simpa [i, smul_tmul'] using gen a x
    | add _ _ hx hy => exact add _ _ hx hy

namespace Expands

variable {i : V →ₛₗ[σ] W}

lemma ext (h : Expands i) {f g : W →ₗ[K] Z} (e : ∀ x, f (i x) = g (i x)) : f = g := by
  ext x
  induction x using h.induction with
  | gen => rw [map_smul, map_smul, e]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

lemma grade [CharZero k] (h : Expands i) (g : Grade k V) :
    ∃ g' : Grade K W, g.SDegree g' 0 i := by
  have aux (t : Kˣ) : ∃ s : W →ₗ[K] W, ∀ j x, g.Homog j x → s (i x) = (t:K)^j • i x := by
    obtain ⟨l,e⟩ := g.exists_assemble fun j =>
      (Down.lower ((t:K)^j • i)).comp (g.piece j).subtype
    obtain ⟨s,f⟩ := h.thru (Down.raise l)
    exact ⟨s, fun j x hx => (f _).trans (e j ⟨x,hx⟩)⟩
  choose s hs using aux
  have sw j x (hx : g.Homog j x) : Weight s j (i x) := fun t => hs t j x hx
  refine ⟨⟨s,?_⟩, .of_pres sw⟩
  intro P hom add x
  induction x using h.induction with
  | gen a x =>
    induction x using g.induction with
    | homog _ _ hx => exact hom _ _ ((sw _ _ hx).smul a)
    | add _ _ hx hy => rw [map_add, smul_add]; exact add _ _ hx hy
  | add _ _ hx hy => exact add _ _ hx hy

lemma degree (h : Expands i) {g : Grade k V} {g' : Grade K W} {t : Grade K Z} {m}
    {f : V →ₛₗ[σ] Z} {f' : W →ₗ[K] Z}
    (hi : g.SDegree g' 0 i) (hf : g.SDegree t m f) (e : ∀ x, f' (i x) = f x) :
    g'.Degree t m f' := by
  intro r y
  induction y using h.induction with
  | gen a x =>
    induction x using g.induction with
    | homog j x hx =>
      rw [map_smul, map_smul, map_smul, hi.pres hx, map_smul, map_smul, e, hf hx,
        zpow_add₀ r.ne_zero, mul_smul, smul_comm _ ((r:K)^m), smul_comm _ ((r:K)^m)]
    | add _ _ hx hy => simp only [map_add, smul_add, hx, hy]
  | add _ _ hx hy => simp only [map_add, smul_add, hx, hy]

variable {U : Type 1} [AddCommGroup U] [Module k U]

private lemma pseudo (p : V →ₗ[k] U) : ∃ q, ∀ x, p ((q : U →ₗ[k] V) (p x)) = p x := by
  obtain ⟨l,hl⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  obtain ⟨s,hs⟩ := l.exists_extend
  refine ⟨s, fun x => ?_⟩
  let y := p.rangeRestrict x
  change p (s y) = _
  rw [show s y = _ from LinearMap.congr_fun hs y]
  exact congrArg Subtype.val (LinearMap.congr_fun hl y)

lemma kernel (hi : Expands i) {j : U →ₛₗ[σ] Z} (hj : Expands j)
    {d : V →ₗ[k] V} {D : W →ₗ[K] W} {p : V →ₗ[k] U} {q : W →ₗ[K] Z}
    (hd : ∀ v, D (i v) = i (d v)) (hp : ∀ v, q (i v) = j (p v))
    {P : W → Prop} (x : W) (hD : D x = 0) (hq : q x = 0)
    (gen : ∀ a : K, ∀ v, d v = 0 → p v = 0 → P (a • i v))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  let b := d.prod p
  obtain ⟨s,hs⟩ := pseudo b
  obtain ⟨l,hl⟩ := hi.thru ((i.comp s).comp (LinearMap.inl ..))
  obtain ⟨r,hr⟩ := hj.thru ((i.comp s).comp (LinearMap.inr ..))
  let F := LinearMap.id - (l ∘ₗ D + r ∘ₗ q)
  rw [← show F x = x by simp [F,hD,hq]]
  clear hD hq
  induction x using hi.induction with
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy
  | gen a v =>
    have : F (i v) = i (v - s (b v)) := by
      change i v - (l _ + r _) = _
      rw [hd, hp, hl, hr, map_sub]
      simp [← map_add, b]
    rw [map_smul, this]
    have e : b (v - s (b v)) = 0 := by rw [map_sub, hs, sub_self]
    exact gen _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)

end Expands

end

open CategoryTheory

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {L : Sys k C} {M : Sys K C} {N : Sys K' C}
  {V : Coeff k C} {W Z : Coeff K C} {m n : ℤ}

namespace Semi

def Full (i : Semi σ V W 0) := ∀ X, Expands (i.app X)

lemma Full.thru {i : Semi σ V W 0} (h : i.Full) (f : Semi σ V Z m) :
    ∃ g : Cycle W Z m, ∀ X x, g.app X (i.app X x) = f.app X x := by
  choose g e using fun X => (h X).thru (f.app X)
  refine ⟨.mk g ?_ (fun X => (h X).degree (i.degree X) (f.degree X) (e X)) ?_, e⟩
  · intro X Y u
    have : Z.res u ∘ₗ g Y = g X ∘ₗ W.res u :=
      (h Y).ext fun _ => by simp [e,i.natural,f.natural]
    exact LinearMap.congr_fun this
  · intro X
    have : (Z.dg X).d ∘ₗ g X = g X ∘ₗ (W.dg X).d :=
      (h X).ext fun _ => by simp [e,i.comm,f.comm]
    exact LinearMap.congr_fun this

lemma exists_full [CharZero k] (V : Coeff k C) (σ : k →+* K) :
    ∃ W : Coeff K C, ∃ i : Semi σ V W 0, i.Full := by
  choose A add mod i hi using fun X => exists_expands σ (V.obj X)
  choose g hg using fun X => (hi X).grade (V.gr X)
  choose d hd using fun X => (hi X).thru ((i X).comp (V.dg X).d)
  choose r hr using fun X Y (u : X ⟶ Y) => (hi Y).thru ((i X).comp (V.res u))
  simp only [LinearMap.comp_apply] at hd hr
  let W : Coeff K C :=
    { obj := A
      res := fun u => r _ _ u
      res_id := fun X => (hi X).ext fun _ => by simp [hr]
      res_comp := fun f g => LinearMap.congr_fun (show _ = r _ _ f ∘ₗ r _ _ g from
        (hi _).ext fun _ => by simp [hr])
      dg := fun X =>
        { toGrade := g X
          d := d X
          degree_d := (hi X).degree (f := (i X).comp (V.dg X).d) (hg X)
            (fun _ _ h => (hg X).pres ((V.dg X).degree_d.homog h)) (hd X)
          dd := LinearMap.congr_fun (show d X ∘ₗ d X = 0 from
            (hi X).ext fun _ => by simp [hd]) }
      degree_res := fun {X Y} f => (hi Y).degree (f := (i X).comp (V.res f)) (hg Y)
        (fun _ _ h => (hg X).pres ((V.degree_res f).homog h)) (hr _ _ f)
      d_res := fun f => LinearMap.congr_fun (show d _ ∘ₗ r _ _ f = r _ _ f ∘ₗ d _ from
        (hi _).ext fun _ => by simp [hr,hd,V.d_res]) }
  exact ⟨W, ⟨i, hr _ _, hg, hd⟩, hi⟩

end Semi

structure Origin (σ : k →+* K) (L : Sys k C) (M : Sys K C)
    extends Semi σ (L.single 0) (M.single 0) 0 where
  full : toSemi.Full

namespace Origin

def Over (u : Origin σ L M) (R : Res J L) (S : Res J M)
    (a : Semi σ R.toCoeff S.toCoeff 0) :=
  ∀ X x, S.ε.app X (a.app X x) = u.app X (R.ε.app X x)

lemma exists_over [CharZero k] (u : Origin σ L M) (R : Res J L) :
    ∃ S : Res J M, ∃ a, u.Over R S a ∧ a.Full := by
  obtain ⟨W,a,ha⟩ := Semi.exists_full R.toCoeff σ
  obtain ⟨ε,hε⟩ := ha.thru (m := 0) (u.toSemi.comp R.ε.semi)
  change ∀ X x, ε.app X (a.app X x) = u.app X (R.ε.app X x) at hε
  refine ⟨⟨W, ε, ?_, ?_⟩, a, hε, ha⟩
  · intro X x
    induction x using (u.full X).induction with
    | gen c x =>
      exact (R.surj x).mono fun Y f ⟨y,hy,e⟩ => ⟨c • a.app Y y,
        by rw [map_smul, a.comm, hy, map_zero, smul_zero],
        by rw [map_smul, hε, e, map_smul]; exact congrArg _ (u.natural f x).symm⟩
    | add x y hx hy =>
      refine (hx.and hy).mono ?_
      rintro Y f ⟨⟨v,hv,e⟩,⟨w,hw,e'⟩⟩
      exact ⟨v+w, by simp [hv,hw], by rw [map_add,e,e',map_add]⟩
  · intro X x hx he
    refine (ha X).kernel (u.full X) (a.comm X) (hε X)
      (P := fun x => Loc J fun Y f => ∃ y, (W.dg Y).d y = W.res f x) x hx he ?_ ?_
    · intro c x hx he
      exact (R.acyclic x hx he).mono fun Y f ⟨y,hy⟩ => ⟨c • a.app Y y,
        by rw [map_smul, a.comm, hy, map_smul, a.natural]⟩
    · intro x y hx hy
      exact (hx.and hy).mono fun _ _ ⟨⟨v,e⟩,⟨w,e'⟩⟩ => ⟨v+w, by rw [map_add,e,e',map_add]⟩

end Origin

end OAI.NumberTheory.Langlands.Hyper
