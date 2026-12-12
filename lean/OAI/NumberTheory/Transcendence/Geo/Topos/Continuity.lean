module

public import OAI.NumberTheory.Transcendence.Geo.Topos.SiteTower
public import OAI.NumberTheory.Transcendence.Geo.Topos.Godement
public import OAI.NumberTheory.Transcendence.Geo.Cx.FilteredColimit

/-!
# Continuity of cohomology: statements and basic properties

`CohCompactSite` is a predicate expressing commutation of (hyper)cohomology
with directed colimits on one site. `SiteTower.IsContinuous` is the analogous
predicate relative to an inverse system of sites. Finally
`SiteTower.Continuity` is the assertion that a coherent tower is continuous.

We prove this last statement in other files. Here we give some easy ways to
use the predicates, e.g. `IsContinuous.const` for constant coefficients
and `cohCompactSite_of_continuous` for a constant tower of sites.

We specify *termwise* lower bounds throughout, for simplicity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v w a b

/-- Cohomology commutes with directed colimits. The universe arguments are:
* `u`: site;
* `v`: index set;
* `w`: stalks of the coefficients.
-/
def CohCompactSite (S : Site.{u}) : Prop :=
  ∀ {I : Type v} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {A : I → CxSh.{u,w} S} {F : CxSh.{u,w} S}
    (f : ∀ ⦃i j⦄, i ≤ j → (A i).Hom (A j)) (g : ∀ i, (A i).Hom F)
    (_refl : ∀ i, f (le_refl i) = .id _)
    (_trans : ∀ {i j k} (h : i ≤ j) (e : j ≤ k), f (h.trans e) = (f e).comp (f h))
    (_comm : ∀ {i j} (h : i ≤ j), (g j).comp (f h) = g i)
    (d : ℤ) (_bdA : ∀ i, (A i).IsGE d) (_bdF : F.IsGE d)
    (_stalk : ∀ p, Cx.IsHColim (fun _ _ h => (f h).app p) (fun i => (g i).app p)),
    Cx.IsHColim (fun _ _ h => (f h).rg) (fun i => (g i).rg)

namespace CxSh.Arrow

variable {S : Site} {T : Site} {R : Site}
variable {A : CxSh S} {B : CxSh T} {C : CxSh R}

def appAt (f : A.Arrow B) {p q} (h : f.base q = p) : A.stalk p ⟶ₖ B.stalk q :=
  h ▸ f.app q

theorem appAt_rfl (f : A.Arrow B) (q) :
    f.appAt (q := q) rfl = f.app q := rfl

theorem congr_appAt {f f' : A.Arrow B} (e : f = f') {p q} {h : f.base q = p} {h' : f'.base q = p} :
    f.appAt h = f'.appAt h' := by cases e; rfl

theorem appAt_comp (f : A.Arrow B) (g : B.Arrow C)
    {p q r} (h : f.base q = p) (h' : g.base r = q) :
    (g.comp f).appAt ((congrArg f.base h').trans h) = (g.appAt h').comp (f.appAt h) := by
  subst p q; rfl

theorem appAt_const (g : Geom T S) {X : Cx} {Y : Cx} (f : X ⟶ₖ Y)
    {p q} (h : g q = p) :
    (const g f).appAt h = f := by
  subst p; rfl

theorem qiso_appAt (f : A.Arrow B) {p q} (h : f.base q = p) :
    (f.appAt h).Qiso ↔ (f.app q).Qiso := by
  subst p; rfl

/-- Change the underlying geometric morphism along an equality. -/
def homOver (f : A.Arrow B) {g} (e : f.base = g) : (g.pullCx A).Hom B :=
  e ▸ f.hom

theorem ofHom_homOver (f : A.Arrow B) {g} (e : f.base = g) :
    ofHom g (f.homOver e) = f := by cases e; rfl

end CxSh.Arrow

namespace SiteTower

open CxSh.Arrow (ofHom)
variable {I : Type w} [Preorder I]

theorem step_proj_apply (S : SiteTower I) {i j} (h : i ≤ j) (p) :
    S.step h (S.proj j p) = S.proj i p :=
  congrArg (fun f => f p) (S.step_proj h)

/-- Coefficient system on an inverse system of sites, including the
cone tip. -/
structure Sys (S : SiteTower.{u,v} I) where
  obj (i : I) : CxSh.{u,a} (S.obj i)
  tip : CxSh.{v,b} S.tip
  step' {i j : I} (h : i ≤ j) : ((S.step h).pullCx (obj i)).Hom (obj j)
  proj' (i : I) : ((S.proj i).pullCx (obj i)).Hom tip
  step_refl' (i) : ofHom _ (step' (le_refl i)) = .id _
  step_trans' {i j k} (h : i ≤ j) (e : j ≤ k) :
    ofHom _ (step' (h.trans e)) = (ofHom _ (step' e)).comp (ofHom _ (step' h))
  step_proj' {i j} (h : i ≤ j) :
    (ofHom _ (proj' j)).comp (ofHom _ (step' h)) = ofHom _ (proj' i)

namespace Sys

variable {S : SiteTower I} (A : Sys S)

@[implicit_reducible]
def step {i j} (h : i ≤ j) : (A.obj i).Arrow (A.obj j) :=
  ofHom _ (A.step' h)

@[implicit_reducible]
def proj (i : I) : (A.obj i).Arrow A.tip :=
  ofHom _ (A.proj' i)

theorem step_base {i j} (h : i ≤ j) : (A.step h).base = S.step h := rfl

theorem proj_base (i : I) : (A.proj i).base = S.proj i := rfl

theorem step_refl (i : I) : A.step (le_refl i) = .id _ :=
  A.step_refl' i

theorem step_trans {i j k} (h : i ≤ j) (e : j ≤ k) :
    A.step (h.trans e) = (A.step e).comp (A.step h) :=
  A.step_trans' h e

theorem step_proj {i j} (h : i ≤ j) :
    (A.proj j).comp (A.step h) = A.proj i :=
  A.step_proj' h

def stalkStep (p : S.tip.pt) ⦃i j⦄ (h : i ≤ j) :
    (A.obj i).stalk (S.proj i p) ⟶ₖ (A.obj j).stalk (S.proj j p) :=
  (A.step h).appAt (S.step_proj_apply h p)

def stalkProj (p : S.tip.pt) (i : I) :
    (A.obj i).stalk (S.proj i p) ⟶ₖ A.tip.stalk p :=
  (A.proj i).app p

theorem stalkStep_refl (p : S.tip.pt) (i : I) :
    A.stalkStep p (le_refl i) = .id _ :=
  CxSh.Arrow.congr_appAt (h' := rfl) (A.step_refl i)

theorem stalkStep_trans (p : S.tip.pt) {i j k} (h : i ≤ j) (e : j ≤ k) :
    A.stalkStep p (h.trans e) = (A.stalkStep p e).comp (A.stalkStep p h) :=
  (CxSh.Arrow.congr_appAt (A.step_trans h e)).trans
    (CxSh.Arrow.appAt_comp _ _ (S.step_proj_apply h p) (S.step_proj_apply e p))

theorem stalk_comm (p : S.tip.pt) {i j} (h : i ≤ j) :
    (A.stalkProj p j).comp (A.stalkStep p h) = A.stalkProj p i :=
  (CxSh.Arrow.appAt_comp _ _ (S.step_proj_apply h p) rfl).symm.trans
    (CxSh.Arrow.congr_appAt (h' := rfl) (A.step_proj h))

def IsGE (d : ℤ) : Prop := (∀ i, (A.obj i).IsGE d) ∧ A.tip.IsGE d

def OnStalks : Prop :=
  ∀ p, Cx.IsHColim (A.stalkStep p) (A.stalkProj p)

theorem onStalks_of_qiso [Nonempty I] (h : ∀ i, (A.proj' i).Qiso) : A.OnStalks :=
  fun p => Cx.IsHColim.of_qiso (A.stalk_comm p) fun i => h i p

end Sys

/-- On this site tower, comparison on stalks implies comparison on
cohomology (assuming a uniform lower degree bound). Universes, in order:
sites, tip, index, stalks on sites, stalks on tip. -/
def IsContinuous (S : SiteTower.{u,v} I) : Prop :=
  ∀ (A : Sys.{u,v,w,a,b} S) (d : ℤ) (_bd : A.IsGE d) (_stalk : A.OnStalks),
    Cx.IsHColim (fun _ _ h => (A.step h).rg) (fun i => (A.proj i).rg)

/-- Continuity for all coherent site towers. -/
class Continuity : Prop where
  continuous {I : Type w} [Preorder I] [IsDirectedOrder I] [Nonempty I]
      {S : SiteTower I} (h : S.Coherent) : IsContinuous.{u,v,w,a,b} S

/-! ## Variants and consequences -/

variable {S : SiteTower.{u,v} I}

section

variable {A : ∀ i, CxSh.{u,a} (S.obj i)} {F : CxSh.{v,b} S.tip}

/-- Unbundled version; does not require definitional equality at base. -/
theorem IsContinuous.arrow (H : IsContinuous.{u,v,w,a,b} S)
    (f : ∀ ⦃i j⦄, i ≤ j → (A i).Arrow (A j)) (g : ∀ i, (A i).Arrow F)
    (hf : ∀ {i j} (h : i ≤ j), (f h).base = S.step h)
    (hg : ∀ i, (g i).base = S.proj i)
    (refl : ∀ i, f (le_refl i) = .id _)
    (trans : ∀ {i j k} (h : i ≤ j) (e : j ≤ k), f (h.trans e) = (f e).comp (f h))
    (comm : ∀ {i j} (h : i ≤ j), (g j).comp (f h) = g i)
    (d : ℤ) (bdA : ∀ i, (A i).IsGE d) (bdF : F.IsGE d)
    (stalk : ∀ p, Cx.IsHColim (X := fun i => (A i).stalk (S.proj i p)) (L := F.stalk p)
      (fun _ _ h => (f h).appAt (by rw [hf, step_proj_apply]))
      (fun i => (g i).appAt (by rw [hg]))) :
    Cx.IsHColim (fun _ _ h => (f h).rg) (fun i => (g i).rg) := by
  let B : Sys S :=
    { obj := A, tip := F
      step' := fun h => (f h).homOver (hf h)
      proj' := fun i => (g i).homOver (hg i)
      step_refl' := fun i => by rw [CxSh.Arrow.ofHom_homOver, refl]
      step_trans' := fun h e => by simp only [CxSh.Arrow.ofHom_homOver]; exact trans h e
      step_proj' := fun h => by simp only [CxSh.Arrow.ofHom_homOver]; exact comm h }
  have hstep {i j} (h : i ≤ j) : B.step h = f h := CxSh.Arrow.ofHom_homOver ..
  have hproj (i : I) : B.proj i = g i := CxSh.Arrow.ofHom_homOver ..
  have hs : B.OnStalks := by
    intro p
    convert stalk p using 1
    · funext i j h
      exact CxSh.Arrow.congr_appAt (hstep h)
    · funext i
      exact CxSh.Arrow.congr_appAt (h := rfl) (hproj i)
  simpa only [hstep, hproj] using H B d ⟨bdA, bdF⟩ hs

end

/-- Continuity with constant coefficients, allowing them to vary along the tower. -/
theorem IsContinuous.const (H : IsContinuous.{u,v,w,a,b} S)
    {X : I → Cx.{a}} {L : Cx.{b}}
    (f : ∀ ⦃i j⦄, i ≤ j → (X i ⟶ₖ X j)) (g : ∀ i, X i ⟶ₖ L)
    (refl : ∀ i, f (le_refl i) = .id _)
    (trans : ∀ {i j k} (h : i ≤ j) (e : j ≤ k), f (h.trans e) = (f e).comp (f h))
    (comm : ∀ {i j} (h : i ≤ j), (g j).comp (f h) = g i)
    (d : ℤ) (bdX : ∀ i, (X i).IsGE d) (bdL : L.IsGE d)
    (colim : Cx.IsHColim f g) :
    Cx.IsHColim
      (fun _ _ h => (CxSh.Arrow.const (S.step h) (f h)).rg)
      (fun i => (CxSh.Arrow.const (S.proj i) (g i)).rg) := by
  refine H.arrow _ _ (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ d
    (fun i _ => bdX i) (fun _ => bdL) ?_
  · intro i
    rw [step_refl, refl]
    rfl
  · intro i j k h e
    rw [step_trans S h e, trans h e]; rfl
  · intro i j h
    rw [← step_proj S h, ← comm h]; rfl
  · intro p
    simp only [CxSh.Arrow.appAt_const]
    exact colim

theorem IsContinuous.const_id [Nonempty I] (H : IsContinuous.{u,v,w,a,a} S)
    (X : Cx.{a}) (d : ℤ) (bd : X.IsGE d) :
    Cx.IsHColim
      (fun _ _ h => (CxSh.Arrow.const (S.step h) (.id X)).rg)
      (fun i => (CxSh.Arrow.const (S.proj i) (.id X)).rg) :=
  H.const _ _ (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) d (fun _ => bd) bd
    (.of_qiso (fun _ => rfl) (fun _ => Cx.Hom.qiso_id))

/-- Continuity on a constant site tower (allowing two different coefficient universes). -/
theorem IsContinuous.hom {T : Site.{u}} (H : IsContinuous.{u,u,w,a,b} (.const I T))
    {A : I → CxSh.{u,a} T} {F : CxSh.{u,b} T}
    (f : ∀ ⦃i j⦄, i ≤ j → (A i).Hom (A j)) (g : ∀ i, (A i).Hom F)
    (refl : ∀ i, f (le_refl i) = .id _)
    (trans : ∀ {i j k} (h : i ≤ j) (e : j ≤ k), f (h.trans e) = (f e).comp (f h))
    (comm : ∀ {i j} (h : i ≤ j), (g j).comp (f h) = g i)
    (d : ℤ) (bdA : ∀ i, (A i).IsGE d) (bdF : F.IsGE d)
    (stalk : ∀ p, Cx.IsHColim (fun _ _ h => (f h).app p) (fun i => (g i).app p)) :
    Cx.IsHColim (fun _ _ h => (f h).rg) (fun i => (g i).rg) := by
  simp only [← CxSh.Hom.rg_arrow]
  unfold SiteTower.const at H
  have haux := H.arrow (A := A) (F := F) (fun _ _ h => (f h).arrow) (fun i => (g i).arrow)
  refine haux (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ d bdA bdF stalk
  · intro i; rw [refl]; rfl
  · intro i j k h e; rw [trans h e, CxSh.Hom.comp_arrow]
  · intro i j h; rw [← CxSh.Hom.comp_arrow, comm]

theorem cohCompactSite_of_continuous {T : Site.{u}}
    (H : ∀ (I : Type v) [Preorder I] [IsDirectedOrder I] [Nonempty I],
      IsContinuous.{u,u,v,w,w} (.const I T)) :
    CohCompactSite.{u,v,w} T := by
  intro I _ _ _
  exact (H I).hom

theorem Continuity.cohCompactSite [Continuity.{u,u,v,w,w}] {T : Site.{u}}
    (H : ∀ (I : Type v) [Preorder I] [IsDirectedOrder I] [Nonempty I],
      (SiteTower.const I T).Coherent) :
    CohCompactSite.{u,v,w} T :=
  cohCompactSite_of_continuous fun I _ _ _ => Continuity.continuous (H I)

end SiteTower

namespace CohCompactSite

variable {S : Site.{u}}

/-- Eventual vanishing form of continuity. -/
theorem eventually_zero (H : CohCompactSite.{u,v,w} S)
    {I : Type v} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {A : I → CxSh.{u,w} S}
    (f : ∀ ⦃i j⦄, i ≤ j → (A i).Hom (A j))
    (refl : ∀ i, f (le_refl i) = .id _)
    (trans : ∀ {i j k} (h : i ≤ j) (e : j ≤ k), f (h.trans e) = (f e).comp (f h))
    (d : ℤ) (bd : ∀ i, (A i).IsGE d)
    (stalk : ∀ p i n (x : ((A i).stalk p).H n),
      ∃ (j : I) (h : i ≤ j), ((f h).app p).H n x = 0)
    (i : I) (n : ℤ) (x : (A i).Rsections.H n) :
    ∃ (j : I) (h : i ≤ j), (f h).rg.H n x = 0 := by
  let Z : Cx.{w} :=
    { E := fun _ => .of PUnit
      d := fun _ => 0
      d_d := fun _ _ _ => rfl }
  have : ∀ k, Subsingleton (Z.E k) := fun _ => inferInstanceAs (Subsingleton PUnit)
  have acy : Z.Acyclic := fun _ => inferInstance
  have hs : ∀ p, Cx.IsHColim (fun _ _ h => (f h).app p)
      (fun j => (0 : (A j).Hom (.const S Z)).app p) := by
    intro p m
    refine IsDirectLimit.of_add ?_ ?_ (fun _ _ => (acy m).elim ..)
      (fun _ => ⟨i, 0, (acy m).elim ..⟩) (fun _ => stalk p _ m _)
    · intro j y
      simp [refl]
    · intro _ _ _ h e y
      simp [trans h e]
  have col := H f _ refl trans (fun _ => by ext; simp) d bd (fun _ _ _ => this _) hs n
  exact col.eq_zero (i := i) (x := x) (by simp)

/-- Local nilpotence of a scalar on stalk cohomology implies local nilpotence
on global cohomology. -/
theorem smul_torsion (H : CohCompactSite.{u,v,w} S)
    {A : CxSh.{u,w} S} (bd : A.BoundedBelow) {R : Type*} [Ring R] [A.Scalar R]
    (r : R) (stalk : ∀ p i (x : (A.stalk p).H i), ∃ n : ℕ, r ^ n • x = 0)
    (i : ℤ) (x : A.Rsections.H i) : ∃ n : ℕ, r ^ n • x = 0 := by
  obtain ⟨d, bd⟩ := bd
  let f : ∀ ⦃i j : ULift.{v} ℕ⦄, i ≤ j → A.Hom A :=
    fun i j _ => A.smulMap (r ^ (j.down - i.down))
  have main := H.eventually_zero (A := fun _ => A) f
  refine Exists.elim (main ?_ ?_ d (fun _ => bd) ?_ (.up 0) i x) ?_
  · intro j
    ext
    simp [f, CxSh.smulMap]
  · intro i j k h e
    have d : k.down - i.down = (k.down - j.down) + (j.down - i.down) := by
      change i.down ≤ j.down at h
      change j.down ≤ k.down at e
      omega
    ext
    simp [f, CxSh.smulMap, d, pow_add, mul_smul]
  · intro p j m y
    obtain ⟨n, e⟩ := stalk p m y
    refine ⟨.up (j.down + n), Nat.le_add_right _ _, ?_⟩
    simpa [f, CxSh.smulMap] using e
  · rintro j ⟨h, e⟩
    rw [show f h = A.smulMap _ from rfl, A.rg_smulMap, Cx.smulMap_H_apply] at e
    exact ⟨_, e⟩

set_option backward.isDefEq.respectTransparency false in
/-- If stalk cohomology is p-primary torsion so is global cohomology. -/
theorem torsion (H : CohCompactSite.{u,v,w} S)
    {A : CxSh.{u,w} S} (bd : A.BoundedBelow) (p : ℕ)
    (stalk : ∀ q i (x : (A.stalk q).H i), ∃ n : ℕ, p ^ n • x = 0)
    (i : ℤ) (x : A.Rsections.H i) : ∃ n : ℕ, p ^ n • x = 0 := by
  let := A.scalarInt
  have aux := H.smul_torsion bd (p : ℤ)
  simp only [← Nat.cast_pow, natCast_zsmul] at aux
  exact aux stalk i x

end CohCompactSite
end OAI.NumberTheory.Transcendence
