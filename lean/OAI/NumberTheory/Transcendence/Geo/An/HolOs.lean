module

public import OAI.NumberTheory.Transcendence.Geo.An.HolFamily
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Models

/-!
# Holomorphic function germs

`HolOs x` is the local ring of germs of `HolAt` scalar functions on a plot
space. On complex manifolds this is the usual analytic local ring via charts.
We supply `holGerm x f` for total functions (only meaningful if `HolAt f x`),
representatives, substitution of germs, and the `HolRing` structure.
-/

@[expose] public section

noncomputable section

open Topology Filter

namespace OAI.NumberTheory.Transcendence.Analytic
open HolRing

variable {X Y Z : Type*} [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] [TopologicalSpace Z] [Plots Z]

def holFamily (x : X) : HolRing.Family (fun _ => ℂ) x where
  allowed :=
    { carrier := {f | HolAt f x}
      mul_mem' := fun h g => RegAt.mul h g
      add_mem' := fun h g => RegAt.add h g
      algebraMap_mem' := fun _ => regAt_const }
  cont _ h := RegAt.continuousAt h
  op_mem f u h hf := by
    have hu : HolAt (fun y i => u i y) x := regAt_pi.mpr h
    change AnalyticAt ℂ f (fun i => u i x) at hf
    apply ((holAt_of_analyticAt hf).comp hu).congr
    filter_upwards [hu.continuousAt.tendsto.eventually hf.eventually_analyticAt] with _ hy
    exact (op_complex hy).symm

/-- Germs of holomorphic functions at a point of a plot space. -/
def HolOs (x : X) := (holFamily x).Stalk

variable {x : X}

instance : CommRing (HolOs x) := inferInstanceAs (CommRing (holFamily x).Stalk)
instance : Algebra ℂ (HolOs x) := inferInstanceAs (Algebra ℂ (holFamily x).Stalk)
instance : HolRing (HolOs x) := inferInstanceAs (HolRing (holFamily x).Stalk)
instance : IsLocalRing (HolOs x) := HolRing.isLocalRing _

open scoped Classical in
/-- Germ represented by a holomorphic function near `x`. -/
def holGerm (x : X) (f : X → ℂ) : HolOs x :=
  if h : HolAt f x then (holFamily x).germ ⟨f, h⟩ else 0

variable {f g : X → ℂ}

theorem holGerm_of_holAt (h : HolAt f x) :
    holGerm x f = (holFamily x).germ ⟨f, h⟩ := dite_eq_left h

/-- A representative, chosen noncanonically. -/
def HolOs.rep (a : HolOs x) : X → ℂ := ((holFamily x).repr a).1

theorem HolOs.holAt_rep (a : HolOs x) : HolAt a.rep x := ((holFamily x).repr a).2

@[simp]
theorem HolOs.holGerm_rep (a : HolOs x) : holGerm x a.rep = a := by
  rw [holGerm_of_holAt a.holAt_rep]
  exact (holFamily x).germ_repr a

theorem holGerm_eq_iff (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x f = holGerm x g ↔ f =ᶠ[𝓝 x] g := by
  rw [holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact (holFamily x).germ_eq_iff

theorem holGerm_congr (h : f =ᶠ[𝓝 x] g) : holGerm x f = holGerm x g := by
  by_cases hf : HolAt f x
  · exact (holGerm_eq_iff hf (hf.congr h)).mpr h
  · have hg : ¬ HolAt g x := fun hg => hf (hg.congr h.symm)
    simp [holGerm, hf, hg]

theorem HolOs.ext_rep {a b : HolOs x} (h : a.rep =ᶠ[𝓝 x] b.rep) : a = b := by
  simpa using holGerm_congr h

theorem value_holGerm (hf : HolAt f x) : value (holGerm x f) = f x := by
  rw [holGerm_of_holAt hf]
  rfl

@[simp]
theorem HolOs.rep_self (a : HolOs x) : a.rep x = value a := by
  simpa using (value_holGerm a.holAt_rep).symm

theorem rep_holGerm (hf : HolAt f x) : (holGerm x f).rep =ᶠ[𝓝 x] f :=
  (holGerm_eq_iff (HolOs.holAt_rep _) hf).mp (HolOs.holGerm_rep _)

@[simp]
theorem holGerm_const (c : ℂ) : holGerm x (fun _ => c) = algebraMap ℂ _ c := by
  rw [holGerm_of_holAt regAt_const]
  exact (holFamily x).germ.commutes c

theorem holGerm_add (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x (fun y => f y + g y) = holGerm x f + holGerm x g := by
  have h : HolAt (fun y => f y + g y) x := hf.add hg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact map_add (holFamily x).germ ⟨f, hf⟩ ⟨g, hg⟩

theorem holGerm_sub (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x (fun y => f y - g y) = holGerm x f - holGerm x g := by
  have h : HolAt (fun y => f y - g y) x := hf.sub hg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact map_sub (holFamily x).germ ⟨f, hf⟩ ⟨g, hg⟩

theorem holGerm_mul (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x (fun y => f y * g y) = holGerm x f * holGerm x g := by
  have h : HolAt (fun y => f y * g y) x := hf.mul hg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact map_mul (holFamily x).germ ⟨f, hf⟩ ⟨g, hg⟩

theorem holGerm_neg (hf : HolAt f x) :
    holGerm x (fun y => -f y) = -holGerm x f := by
  have h : HolAt (fun y => -f y) x := hf.neg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf]
  exact map_neg (holFamily x).germ ⟨f, hf⟩

variable {ι : Type} [Fintype ι]

theorem op_holGerm {u : ι → X → ℂ} (hu : ∀ i, HolAt (u i) x)
    (p : (ι → ℂ) → ℂ) (hp : AnalyticAt ℂ p (fun i => u i x)) :
    op p (fun i => holGerm x (u i)) =
      holGerm x (fun y => p (fun i => u i y)) := by
  have hu' : HolAt (fun y i => u i y) x := regAt_pi.mpr hu
  have h : HolAt (fun y => p (fun i => u i y)) x :=
    (holAt_of_analyticAt hp).comp hu'
  simp_rw [holGerm_of_holAt h, holGerm_of_holAt (hu _)]
  refine ((holFamily x).op_germ p (fun i => ⟨u i, hu i⟩) hp).trans ?_
  apply (holFamily x).germ_eq_iff.mpr
  filter_upwards [hu'.continuousAt.tendsto.eventually hp.eventually_analyticAt] with _ hy
  exact op_complex hy

namespace HolOs

theorem rep_op (v : ι → HolOs x) (p : (ι → ℂ) → ℂ)
    (hp : AnalyticAt ℂ p (value ∘ v)) :
    (op p v).rep =ᶠ[𝓝 x] fun y => p (fun i => (v i).rep y) := by
  have h : AnalyticAt ℂ p (fun i => (v i).rep x) := by
    simp only [rep_self]
    exact hp
  have h₁ (i : ι) := (v i).holAt_rep
  apply (holGerm_eq_iff (HolOs.holAt_rep _)
    ((holAt_of_analyticAt h).comp (regAt_pi.mpr h₁))).mp
  simpa [Function.comp_def] using op_holGerm h₁ p h

def preAux {s : X → Y} (hs : HolAt s x) :
    (holFamily (s x)).allowed →ₐ[ℂ] (holFamily x).allowed where
  toFun g := ⟨g.1 ∘ s, (show HolAt g.1 (s x) from g.2).comp hs⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl

/-- Pullback on germs. -/
def pull (s : X → Y) (hs : HolAt s x) : Hom (HolOs (s x)) (HolOs x) :=
  (holFamily _).liftHom ((holFamily x).germ.comp (preAux hs))
    (fun _ hu => Eq.trans
      (((holFamily x).germ_eq_iff (v := 0)).mpr (hs.continuousAt.tendsto.eventually hu))
      (map_zero (holFamily x).germ))
    (fun _ => rfl)
    (fun p u hp => ((holFamily x).op_germ p (preAux hs ∘ u) hp).symm)

theorem pull_holGerm (s : X → Y) (hs : HolAt s x)
    {p : Y → ℂ} (hp : HolAt p (s x)) :
    pull s hs (holGerm (s x) p) = holGerm x (p ∘ s) := by
  rw [holGerm_of_holAt hp, holGerm_of_holAt (hp.comp hs)]
  rfl

theorem rep_pull (s : X → Y) (hs : HolAt s x) (a : HolOs (s x)) :
    (pull s hs a).rep =ᶠ[𝓝 x] a.rep ∘ s := by
  apply (holGerm_eq_iff (holAt_rep _) (a.holAt_rep.comp hs)).mp
  rw [← pull_holGerm s hs a.holAt_rep, holGerm_rep, holGerm_rep]

@[simp]
theorem pull_id (a : HolOs x) : pull id regAt_id a = a :=
  ext_rep (rep_pull id regAt_id a)

theorem pull_comp (s : X → Y) (hs : HolAt s x)
    (t : Y → Z) (ht : HolAt t (s x)) (a : HolOs (t (s x))) :
    pull (fun x => t (s x)) (ht.comp hs) a = pull s hs (pull t ht a) := by
  rw [← holGerm_rep a, pull_holGerm (fun x => t (s x)) _ a.holAt_rep,
    pull_holGerm _ _ a.holAt_rep,
    pull_holGerm _ _ (a.holAt_rep.comp ht)]
  rfl

/-- Pullback on germs, allowing an equation for the target point. -/
def pull' (s : X → Y) (hs : HolAt s x) {y : Y} (e : s x = y) :
    Hom (HolOs y) (HolOs x) :=
  e ▸ pull s hs

theorem pull'_holGerm (s : X → Y) (hs : HolAt s x) {y : Y} (e : s x = y)
    {p : Y → ℂ} (hp : HolAt p y) :
    pull' s hs e (holGerm y p) = holGerm x (p ∘ s) := by
  subst y
  exact pull_holGerm _ _ hp

theorem rep_pull' (s : X → Y) (hs : HolAt s x) {y : Y} (e : s x = y)
    (a : HolOs y) :
    (pull' s hs e a).rep =ᶠ[𝓝 x] a.rep ∘ s := by
  subst y
  exact rep_pull _ _ _

theorem pull'_congr {s t : X → Y} (h : s =ᶠ[𝓝 x] t)
    (hs : HolAt s x) (ht : HolAt t x)
    {y : Y} (es : s x = y) (et : t x = y) :
    pull' s hs es = pull' t ht et := by
  ext a
  exact ext_rep ((rep_pull' _ _ _ a).trans ((h.fun_comp a.rep).trans
    (rep_pull' _ _ _ a).symm))

end HolOs

namespace HolOs

variable {A : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]
  {c : ι → ℂ}

/-- Germ of a coordinate. -/
def coord (c : ι → ℂ) (i : ι) : HolOs c :=
  holGerm c (fun z => z i)

omit [Fintype ι] in
@[simp]
theorem value_coord (i : ι) : value (coord c i) = c i :=
  value_holGerm (regAt_apply _)

theorem op_coord (f : (ι → ℂ) → ℂ) (hf : AnalyticAt ℂ f c) :
    op f (coord c) = holGerm c f :=
  op_holGerm (fun _ => regAt_apply _) _ hf

theorem op_coord_rep (a : HolOs c) : op a.rep (coord c) = a :=
  (op_coord _ a.holAt_rep.analyticAt).trans a.holGerm_rep

theorem hom_coord_ext {φ ψ : Hom (HolOs c) A}
    (h : ∀ i, φ (coord c i) = ψ (coord c i)) : φ = ψ := by
  ext a
  rw [← op_coord_rep a, Hom.map_op, Hom.map_op]
  exact congrArg (op _) (funext h)

variable (v : ι → A) (h : value ∘ v = c)

include h in
theorem op_rep_holGerm {f : (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f c) :
    op (holGerm c f).rep v = op f v := by
  apply op_congr
  rw [h]
  exact rep_holGerm (holAt_iff.mpr hf)

def evalAux : (holFamily c).allowed →ₐ[ℂ] A := by
  have hf (a : (holFamily c).allowed) : AnalyticAt ℂ a.1 (value ∘ v) := by
    rw [h]
    exact holAt_iff.mp a.2
  exact
    { toFun := fun a => op a.1 v
      map_one' := (op_const 1 v).trans (map_one _)
      map_zero' := (op_const 0 v).trans (map_zero _)
      map_mul' := fun a b => op_mul (hf a) (hf b)
      map_add' := fun a b => op_add (hf a) (hf b)
      commutes' := fun _ => op_const _ _ }

/-- The local ring of affine space is free on coordinates with fixed values. -/
def eval : Hom (HolOs c) A :=
  (holFamily c).liftHom (evalAux v h)
    (by
      intro a e
      change op a.1 v = 0
      refine (op_congr (g := fun _ => 0) (by rw [h]; exact e)).trans ?_
      rw [op_const, map_zero])
    (by
      intro a
      change value (op a.1 v) = a.1 c
      rw [value_op, h]
      rw [h]
      exact holAt_iff.mp a.2)
    (by
      intro κ _ f u hf
      let g : (ι → ℂ) → κ → ℂ := fun t i => (u i).1 t
      have hg : AnalyticAt ℂ g (value ∘ v) := by
        rw [h]
        exact AnalyticAt.pi fun i => holAt_iff.mp (u i).2
      have hf' : AnalyticAt ℂ f (g (value ∘ v)) := by rw [h]; exact hf
      refine Eq.trans (op_congr ?_) (op_comp hf' hg)
      filter_upwards [hg.continuousAt.tendsto.eventually hf'.eventually_analyticAt] with _ ht
      exact op_complex ht)

theorem eval_holGerm {f : (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f c) :
    eval v h (holGerm c f) = op f v := by
  rw [holGerm_of_holAt (holAt_iff.mpr hf)]
  rfl

@[simp]
theorem eval_coord (i : ι) :
    eval v h (coord c i) = v i :=
  (eval_holGerm v h (analyticAt_coord i)).trans (HolRing.op_coord _ _)

end HolOs

end OAI.NumberTheory.Transcendence.Analytic
