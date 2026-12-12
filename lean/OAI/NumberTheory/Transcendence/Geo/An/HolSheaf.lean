module

public import OAI.NumberTheory.Transcendence.Geo.An.HolOs
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Top
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Map

/-!
# The holomorphic sheaf

* `HolSheaf X` is the concrete ring sheaf of holomorphic functions via plots.
* `RingSh.IsHol`: a sheaf whose stalks support holomorphic operations,
  complex values of sections being continuous. For instance `HolSheaf`.
* If in fact the values are holomorphic, then there's a canonical map to
  `HolSheaf`.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence
open Analytic HolRing

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace RingSh

variable (R : RingSh (TopSite X)) (S : RingSh (TopSite Y))
  [∀ x : X, Algebra ℂ (R x)] [∀ x : X, HolRing (R x)]
  [∀ y : Y, Algebra ℂ (S y)] [∀ y : Y, HolRing (S y)]

/-- A sheaf with holomorphic operations. -/
class IsHol : Prop where
  continuousAt {x : X} {s : R.Raw} :
    R.RegAt x s → ContinuousAt (fun y : X => value (s y)) x
  regAt_op {ι : Type} [Fintype ι] {x : X} {s : ι → R.Raw} {p : (ι → ℂ) → ℂ} :
    (∀ i, R.RegAt x (s i)) → AnalyticAt ℂ p (fun i => value (s i x)) →
      R.RegAt x (fun y : X => op p (fun i => s i y))

theorem regAt_algebraMap [R.IsHol] (x : X) (c : ℂ) :
    R.RegAt x (fun y => algebraMap ℂ (R y) c) := by
  simpa only [op_const] using IsHol.regAt_op (fun _ : Unit => R.regAt_zero x)
    (p := fun _ => c) analyticAt_const

/-- Complex values are holomorphic on the given plot space. -/
def HolValues [Plots X] : Prop :=
  ∀ ⦃x : X⦄ ⦃s : R.Raw⦄, R.RegAt x s → HolAt (fun y : X => value (s y)) x

end RingSh

namespace Analytic.HolRing

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] [HolRing A] [HolRing B] [HolRing C]

structure IsHom (φ : A →+* B) : Prop where
  value_apply (x : A) : value (φ x) = value x
  map_op {ι : Type} [Fintype ι] (p : (ι → ℂ) → ℂ) (v : ι → A) :
    φ (op p v) = op p (fun i => φ (v i))

theorem Hom.isHom (φ : Hom A B) : IsHom φ.toRingHom :=
  ⟨φ.value_apply, φ.map_op⟩

theorem IsHom.commutes {φ : A →+* B} (h : IsHom φ) (c : ℂ) :
    φ (algebraMap ℂ A c) = algebraMap ℂ B c := by
  simpa only [op_const] using h.map_op (fun _ => c) (fun _ : Unit => (0:A))

def ofIsHom (φ : A →+* B) (h : IsHom φ) : Hom A B :=
  ⟨⟨φ, h.commutes⟩, h.value_apply, h.map_op⟩

@[simp] theorem ofIsHom_apply (φ : A →+* B) (h : IsHom φ) (x : A) :
    ofIsHom φ h x = φ x := rfl

theorem IsHom.comp {φ : B →+* C} {ψ : A →+* B} (h : IsHom φ) (h' : IsHom ψ) :
    IsHom (φ.comp ψ) :=
  ((ofIsHom φ h).comp (ofIsHom ψ h')).isHom

end Analytic.HolRing

namespace RingSh

variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
  [∀ x : X, Algebra ℂ (R x)] [∀ x : X, HolRing (R x)]
  [∀ y : Y, Algebra ℂ (S y)] [∀ y : Y, HolRing (S y)]

def Map.IsHol {f : Geom (TopSite X) (TopSite Y)} (φ : Map f S R) : Prop :=
  ∀ x : X, HolRing.IsHom (φ x)

def Hom.IsHol {T : RingSh (TopSite X)}
    [∀ x : X, Algebra ℂ (T x)] [∀ x : X, HolRing (T x)] (φ : Hom T R) : Prop :=
  ∀ x : X, HolRing.IsHom (φ.stalk x)

end RingSh

namespace Analytic

variable [Plots X] [Plots Y] [Plots Z]

def holSheafData (X : Type) [TopologicalSpace X] [Plots X] :
    RingSh.GermData (fun x : X => HolOs x) where
  RegAt x s := ∃ f : X → ℂ, HolAt f x ∧ ∀ᶠ y in 𝓝 x, holGerm y f = s y
  congr := by
    rintro _ _ _ ⟨f, hf, e⟩ h
    exact ⟨f, hf, (e.and h).mono fun _ hy => hy.1.trans hy.2⟩
  eventually := by
    rintro _ _ ⟨f, hf, e⟩
    filter_upwards [hf.eventually, eventually_eventually_nhds.mpr e] with _ hy h
    exact ⟨f, hy, h⟩
  exists_regAt a :=
    ⟨fun y => holGerm y a.rep, ⟨_, a.holAt_rep, Eventually.of_forall fun _ => rfl⟩,
      a.holGerm_rep⟩
  local_eq := by
    rintro x s t ⟨f,hf,ef⟩ ⟨g,hg,eg⟩ h
    have := (holGerm_eq_iff hf hg).mp ((ef.self_of_nhds.trans h).trans eg.self_of_nhds.symm)
    filter_upwards [ef,eg,this.eventuallyEq_nhds] with _ h₁ h₂ h₃
    rw [← h₁, ← h₂]
    exact holGerm_congr h₃
  zero := ⟨fun _ => 0, regAt_const, Eventually.of_forall fun _ =>
      (holGerm_const _).trans (map_zero _)⟩
  one := ⟨fun _ => 1, regAt_const, Eventually.of_forall fun _ =>
      (holGerm_const _).trans (map_one _)⟩
  neg := by
    rintro _ _ ⟨f,hf,ef⟩
    refine ⟨_,hf.neg,?_⟩
    filter_upwards [ef,hf.eventually] with _ h h'
    exact (holGerm_neg h').trans (congrArg _ h)
  add := by
    rintro _ _ _ ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨_,hf.add hg,?_⟩
    filter_upwards [ef,eg,hf.eventually,hg.eventually] with _ a b c d
    exact (holGerm_add c d).trans (congrArg₂ _ a b)
  mul := by
    rintro _ _ _ ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨_,hf.mul hg,?_⟩
    filter_upwards [ef,eg,hf.eventually,hg.eventually] with _ a b c d
    exact (holGerm_mul c d).trans (congrArg₂ _ a b)

/-- Sheaf of holomorphic functions via plots. -/
@[implicit_reducible] def HolSheaf (X : Type) [TopologicalSpace X] [Plots X] :
    RingSh (TopSite X) := (holSheafData X).ringSh

namespace HolSheaf

instance (x : X) : Algebra ℂ (HolSheaf X x) :=
  inferInstanceAs (Algebra ℂ (HolOs x))
instance (x : X) : HolRing (HolSheaf X x) :=
  inferInstanceAs (HolRing (HolOs x))
instance (x : X) : IsLocalRing (HolSheaf X x) :=
  HolRing.isLocalRing _

variable {x : X} {s : (HolSheaf X).Raw}

/-- Germ assignment. -/
def germ (f : X → ℂ) : (HolSheaf X).Raw := fun x => holGerm x f

theorem regAt_iff :
    (HolSheaf X).RegAt x s ↔
      ∃ f : X → ℂ, HolAt f x ∧ ∀ᶠ y : X in 𝓝 x, holGerm y f = s y :=
  (holSheafData X).regAt_ringSh

theorem regAt_germ {f : X → ℂ} (h : HolAt f x) :
    (HolSheaf X).RegAt x (germ f) :=
  regAt_iff.mpr ⟨f,h,Eventually.of_forall fun _ => rfl⟩

theorem regAt_values (h : (HolSheaf X).RegAt x s) :
    HolAt (fun y : X => value (s y)) x ∧
    holGerm x (fun y : X => value (s y)) = s x := by
  obtain ⟨f,hf,ef⟩ := regAt_iff.mp h
  have e : f =ᶠ[𝓝 x] fun y : X => value (s y) := by
    filter_upwards [hf.eventually, ef] with _ hy h
    rw [← h]
    exact (value_holGerm hy).symm
  exact ⟨hf.congr e, (holGerm_congr e.symm).trans ef.self_of_nhds⟩

theorem holValues (X : Type) [TopologicalSpace X] [Plots X] :
    (HolSheaf X).HolValues := fun _ _ h => (regAt_values h).1

instance : (HolSheaf X).IsHol where
  continuousAt h := (regAt_values h).1.continuousAt
  regAt_op := by
    intro ι _ x t p ht hp
    let f (i : ι) (y : X) := value (t i y)
    have hf : HolAt (fun y i => f i y) x :=
      regAt_pi.mpr fun i => (regAt_values (ht i)).1
    apply regAt_iff.mpr
    refine ⟨fun y => p (fun i => f i y), (holAt_of_analyticAt hp).comp hf, ?_⟩
    filter_upwards [eventually_all.mpr (fun i => (ht i).eventually),
        hf.continuousAt.tendsto.eventually hp.eventually_analyticAt] with y hy h
    refine (op_holGerm (fun i => (regAt_values (hy i)).1) p h).symm.trans ?_
    exact congrArg (op p) (funext fun i => (regAt_values (hy i)).2)

/-- Functoriality in a holomorphic map. -/
def map (f : C(X, Y)) (hf : ∀ x, HolAt f x) :
    RingSh.Map (TopSite.map f) (HolSheaf Y) (HolSheaf X) where
  stalk x := (HolOs.pull f (hf x)).toRingHom
  good := by
    apply Sheets.map_pull_iff.mpr
    intro x s hs
    apply regAt_iff.mpr
    obtain ⟨g,hg,eg⟩ := regAt_iff.mp hs
    refine ⟨g ∘ f,hg.comp (hf x),?_⟩
    filter_upwards [(f.continuousAt x).tendsto.eventually (hg.eventually.and eg)] with y hy
    exact (HolOs.pull_holGerm f (hf y) hy.1).symm.trans (congrArg _ hy.2)

theorem map_stalk (f : C(X, Y)) (hf : ∀ x, HolAt f x) (x : X) :
    (map f hf).stalk x = (HolOs.pull f (hf x)).toRingHom := rfl

theorem map_stalk' (f : C(X, Y)) (hf : ∀ x, HolAt f x) (x : X) (y : Y) (e : f x = y) :
    (map f hf).stalk' x y e = (HolOs.pull' f (hf x) e).toRingHom := by subst y; rfl

theorem map_isHol (f : C(X, Y)) (hf : ∀ x, HolAt f x) : (map f hf).IsHol :=
  fun x => (HolOs.pull f (hf x)).isHom

theorem map_id :
    (map (ContinuousMap.id X) (fun _ => regAt_id)).castBase TopSite.map_id =
      RingSh.Map.id (HolSheaf X) := by
  apply RingSh.Map.ext_raw
  intro s
  rw [RingSh.Map.castBase_rawMap]
  funext x
  exact HolOs.pull_id (s x)

theorem map_comp (f : C(X, Y)) (hf : ∀ x, HolAt f x) (g : C(Y, Z)) (hg : ∀ y, HolAt g y) :
    (map (g.comp f) (fun x => (hg _).comp (hf x))).castBase (TopSite.map_comp g f) =
      (map f hf).comp (map g hg) := by
  apply RingSh.Map.ext_raw
  intro s
  rw [RingSh.Map.castBase_rawMap]
  funext x
  exact HolOs.pull_comp _ (hf x) _ (hg _) _

end HolSheaf
end Analytic

namespace Analytic.HolRing.Family

variable {x : X} {f : X → Y}
    {A : X → Type*} [∀ x, CommRing (A x)] [∀ x, Algebra ℂ (A x)] [∀ x, HolRing (A x)]
    (F : Family A x)
    {R : RingSh (TopSite Y)}
    (hf : ContinuousAt f x)
    (v : ∀ z : X, R (f z) →+* A z)
    (h : ∀ s : R.Raw, R.RegAt (f x) s → (fun z => v z (s (f z))) ∈ F.allowed)

include hf h

theorem exists_liftRingSh_aux (a : R (f x)) :
    ∃ b : F.Stalk, ∀ (s : R.Raw) (hs : R.RegAt (f x) s), s (f x) = a →
      b = F.germ ⟨_, h s hs⟩ := by
  obtain ⟨s, hs, rfl⟩ := R.exists_regAt a
  refine ⟨F.germ ⟨_, h s hs⟩, fun t ht e => F.germ_eq_iff.mpr ?_⟩
  exact (hf.tendsto.eventually (hs.eventuallyEq ht e.symm)).mono fun z => congrArg (v z)

theorem exists_liftRingSh :
    ∃ φ : R (f x) →+* F.Stalk,
      ∀ (s : R.Raw) (hs : R.RegAt (f x) s), φ (s (f x)) = F.germ ⟨_, h s hs⟩ := by
  choose φ hφ using F.exists_liftRingSh_aux hf v h
  refine ⟨{ toFun := φ, map_zero' := ?_, map_one' := ?_, map_add' := ?_, map_mul' := ?_ },
    fun s hs => hφ _ s hs rfl⟩
  · refine (hφ _ _ (R.regAt_one _) rfl).trans (Eq.trans ?_ (map_one F.germ))
    exact congrArg F.germ (Subtype.ext (funext fun z => map_one (v z)))
  · intro a b
    obtain ⟨s, hs, rfl⟩ := R.exists_regAt a
    obtain ⟨t, ht, rfl⟩ := R.exists_regAt b
    refine (hφ _ _ (hs.mul ht) rfl).trans ?_
    rw [hφ _ _ hs rfl, hφ _ _ ht rfl, ← map_mul]
    exact congrArg F.germ (Subtype.ext (funext fun z => map_mul (v z) _ _))
  · refine (hφ _ _ (R.regAt_zero _) rfl).trans (Eq.trans ?_ (map_zero F.germ))
    exact congrArg F.germ (Subtype.ext (funext fun z => map_zero (v z)))
  · intro a b
    obtain ⟨s, hs, rfl⟩ := R.exists_regAt a
    obtain ⟨t, ht, rfl⟩ := R.exists_regAt b
    refine (hφ _ _ (hs.add ht) rfl).trans ?_
    rw [hφ _ _ hs rfl, hφ _ _ ht rfl, ← map_add]
    exact congrArg F.germ (Subtype.ext (funext fun z => map_add (v z) _ _))

def liftRingSh : R (f x) →+* F.Stalk :=
  (F.exists_liftRingSh hf v h).choose

theorem liftRingSh_apply (s : R.Raw) (hs : R.RegAt (f x) s) :
    F.liftRingSh hf v h (s (f x)) = F.germ ⟨_, h s hs⟩ :=
  (F.exists_liftRingSh hf v h).choose_spec s hs

theorem value_liftRingSh (a : R (f x)) :
    value (F.liftRingSh hf v h a) = value (v x a) := by
  obtain ⟨s,hs,rfl⟩ := R.exists_regAt a
  rw [liftRingSh_apply _ _ _ _ _ hs]
  rfl

variable [∀ y : Y, Algebra ℂ (R y)] [∀ y : Y, HolRing (R y)] [R.IsHol]

theorem liftRingSh_isHom (hv : ∀ z, IsHom (v z)) : IsHom (F.liftRingSh hf v h) := by
  let φ := F.liftRingSh hf v h
  have hφ (a : R (f x)) : value (φ a) = value a :=
    (F.value_liftRingSh hf v h a).trans ((hv x).value_apply a)
  refine ⟨hφ, ?_⟩
  intro ι _ p u
  change φ (op p u) = op p (φ ∘ u)
  by_cases hp : AnalyticAt ℂ p (value ∘ u)
  · choose s hs e using fun i => R.exists_regAt (u i)
    replace e : (fun i => s i (f x)) = u := funext e
    subst u
    have ht := RingSh.IsHol.regAt_op hs hp
    refine (F.liftRingSh_apply hf v h _ ht).trans ?_
    let w (i) : F.allowed := ⟨_, h _ (hs i)⟩
    have e : φ ∘ (fun i => s i (f x)) = fun i => F.germ (w i) :=
      funext fun i => F.liftRingSh_apply hf v h _ (hs i)
    have hw : AnalyticAt ℂ p (fun i => value ((w i).1 x)) := by
      simpa only [w, (hv x).value_apply, Function.comp_def] using hp
    rw [e, F.op_germ p w hw]
    apply congrArg F.germ
    exact Subtype.ext (funext fun z => (hv z).map_op _ _)
  · have hp' : ¬AnalyticAt ℂ p (value ∘ (φ ∘ u)) := by
      simpa only [Function.comp_def, hφ] using hp
    rw [op_undefined hp, op_undefined hp', map_zero]

end Analytic.HolRing.Family

namespace Analytic.HolSheaf

variable [Plots X] {f : C(X, Y)} {R : RingSh (TopSite Y)}
    (φ ψ : RingSh.Map (TopSite.map f) R (HolSheaf X))

theorem map_ext (h : ∀ (x : X) (a : R (f x)), value (φ x a) = value (ψ x a)) :
    φ = ψ := by
  ext x a
  obtain ⟨s,hs,rfl⟩ := R.exists_regAt a
  have H (p : RingSh.Map (TopSite.map f) R (HolSheaf X)) :
      holGerm x (fun y : X => value (p y (s (f y)))) = p x (s (f x)) :=
    (regAt_values (Sheets.map_pull_iff.mp p.good x s hs)).2
  refine (H φ).symm.trans (Eq.trans ?_ (H ψ))
  exact congrArg (holGerm x) (funext fun y => h y _)

variable (f) (v : ∀ x : X, R (f x) →+* ℂ)
    (h : ∀ (x : X) (s : R.Raw), R.RegAt (f x) s → HolAt (fun y : X => v y (s (f y))) x)

def ofValuesStalk (x : X) : R (f x) →+* HolOs x :=
  (holFamily x).liftRingSh (f.continuousAt x) v (h x)

theorem ofValuesStalk_apply (x : X) (s : R.Raw) (hs : R.RegAt (f x) s) :
    ofValuesStalk f v h x (s (f x)) = holGerm x (fun y : X => v y (s (f y))) :=
  ((holFamily x).liftRingSh_apply (f.continuousAt x) v (h x) s hs).trans
    (holGerm_of_holAt (h x s hs)).symm

/-- Construct a map into the holomorphic sheaf by specifying values. -/
def ofValues : RingSh.Map (TopSite.map f) R (HolSheaf X) where
  stalk := ofValuesStalk f v h
  good := by
    apply Sheets.map_pull_iff.mpr
    intro x s hs
    apply regAt_iff.mpr
    refine ⟨_,h x s hs,?_⟩
    exact ((f.continuousAt x).tendsto.eventually hs.eventually).mono fun y hy =>
      (ofValuesStalk_apply f v h y s hy).symm

theorem value_ofValues (x : X) (a : R (f x)) :
    value ((ofValues f v h) x a) = v x a :=
  (holFamily x).value_liftRingSh (f.continuousAt x) v (h x) a

theorem ofValues_apply (x : X) (s : R.Raw) (hs : R.RegAt (f x) s) :
    ofValues f v h x (s (f x)) = holGerm x (fun y : X => v y (s (f y))) :=
  ofValuesStalk_apply f v h x s hs

theorem ofValues_isHol
    [∀ y : Y, Algebra ℂ (R y)] [∀ y : Y, HolRing (R y)] [R.IsHol]
    (hv : ∀ x, HolRing.IsHom (v x)) : (ofValues f v h).IsHol :=
  fun x => (holFamily x).liftRingSh_isHom (f.continuousAt x) v (h x) hv

end Analytic.HolSheaf

namespace RingSh.HolValues

variable [Plots X] {R : RingSh (TopSite X)}
    [∀ x : X, Algebra ℂ (R x)] [∀ x : X, HolRing (R x)] (h : R.HolValues)

/-- The canonical map to the sheaf of holomorphic functions. -/
def toHolSheaf : R.Hom (HolSheaf X) where
  stalk := (HolSheaf.ofValues (R := R) (ContinuousMap.id X)
    (fun _ => value.toRingHom) (fun _ _ hs => h hs)).stalk
  good := Sheets.map_of_regAt fun x s hs =>
    Sheets.map_pull_iff.mp (HolSheaf.ofValues (R := R) (ContinuousMap.id X)
      (fun _ => value.toRingHom) (fun _ _ hs => h hs)).good x s hs

theorem value_toHolSheaf (x : X) (a : R x) :
    value (h.toHolSheaf.stalk x a) = value a :=
  HolSheaf.value_ofValues (R := R) (ContinuousMap.id X)
    (fun _ => value.toRingHom) (fun _ _ hs => h hs) x a

theorem toHolSheaf_apply (x : X) (s : R.Raw) (hs : R.RegAt x s) :
    h.toHolSheaf.stalk x (s x) = holGerm x (fun y : X => value (s y)) :=
  HolSheaf.ofValues_apply (R := R) (ContinuousMap.id X)
    (fun _ => value.toRingHom) (fun _ _ hs => h hs) x s hs

theorem toHolSheaf_isHol [R.IsHol] : h.toHolSheaf.IsHol :=
  fun x => HolSheaf.ofValues_isHol (R := R) (ContinuousMap.id X)
    (fun _ => value.toRingHom) (fun _ _ hs => h hs) (fun _ => (residue _).isHom) x

end RingSh.HolValues

end OAI.NumberTheory.Transcendence
