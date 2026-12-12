module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Basic

/-!
# Test spaces

A space equipped with a specified simplicial subset of its singular set,
and continuous maps respecting these. We will compare cohomology
using various choices of test simplices (smooth, semialgebraic, etc.)
via sheaf cohomology.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.Betti

/-! ### Rational affine maps of simplices -/

variable {n m k : ℕ}

/-- Rational simplex point. -/
def RatPt (x : simplex n) : Prop := ∀ i, ∃ r : ℚ, (r : ℝ) = x.val i

theorem ratPt_vertex (j : Fin (n + 1)) : RatPt (vertex j) := by
  intro i
  by_cases e : i = j
  · exact ⟨1, by simp [vertex, e]⟩
  · exact ⟨0, by simp [vertex, e]⟩

/-- Affine simplex given its vertices. -/
def blend (v : Fin (n + 1) → simplex m) : C(simplex n, simplex m) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    Convex.sum_mem (BarycentricSimplex.convex _) (fun i _ => x.property.1 i) x.property.2
      (fun i _ => (v i).property)⟩
  continuous_toFun := (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const).subtype_mk _

theorem blend_val (v : Fin (n + 1) → simplex m) (x) :
    (blend v x).val = ∑ i, x.val i • (v i).val := rfl

theorem blend_coord (v : Fin (n + 1) → simplex m) (x) (j) :
    (blend v x).val j = ∑ i, x.val i * (v i).val j := by
  rw [blend_val, Finset.sum_apply]; rfl

theorem RatPt.blend {x : simplex n} (h : RatPt x) {v : Fin (n + 1) → simplex m}
    (hv : ∀ i, RatPt (v i)) : RatPt (blend v x) := by
  intro j
  choose t ht using h
  choose s hs using fun i => hv i j
  exact ⟨∑ i, t i * s i, by simp only [Rat.cast_sum, Rat.cast_mul, ht, hs, blend_coord]⟩

@[simp]
theorem blend_vertex (v : Fin (n + 1) → simplex m) (i) :
    blend v (vertex i) = v i := by
  apply Subtype.ext
  simp [blend_val, vertex, Pi.single_apply]

theorem blend_comp (w : Fin (m + 1) → simplex k) (v : Fin (n + 1) → simplex m) :
    (blend w).comp (blend v) = blend (fun i => blend w (v i)) := by
  refine ContinuousMap.ext fun x => Subtype.ext (funext fun j => ?_)
  simp only [ContinuousMap.comp_apply, blend_coord, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem simplexMap_eq_blend (f : Fin (n + 1) → Fin (m + 1)) :
    simplexMap f = blend (fun i => vertex (f i)) := by
  refine ContinuousMap.ext fun x => Subtype.ext (funext fun j => ?_)
  rw [blend_coord]
  change FunOnFinite.linearMap ℝ ℝ f x.val j = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  simp [vertex, Pi.single_apply, eq_comm]

@[simp]
theorem blend_id :
    blend (vertex (n := n)) = ContinuousMap.id _ :=
  (simplexMap_eq_blend (n := n) id).symm.trans simplexMap_id

theorem blend_comp_simplexMap (v : Fin (m + 1) → simplex k) (f : Fin (n + 1) → Fin (m + 1)) :
    (blend v).comp (simplexMap f) = blend (v ∘ f) := by
  simp only [simplexMap_eq_blend, blend_comp, blend_vertex]
  rfl

theorem blend_comp_face (v : Fin (n + 2) → simplex k) (j) :
    (blend v).comp (face j) = blend (fun i => v (j.succAbove i)) :=
  blend_comp_simplexMap _ _

@[simp]
theorem blend_const (p : simplex m) :
    blend (fun _ : Fin (n + 1) => p) = ContinuousMap.const _ p := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  rw [blend_val, ← Finset.sum_smul, x.property.2, one_smul]
  rfl

/-- Sum coordinates marked `1`, for prism times. -/
def clock (b : Fin (n + 1) → Fin 2) : C(simplex n, unitInterval) where
  toFun x := ⟨(simplexMap (m := 1) b x).val 1,
    (simplexMap (m := 1) b x).property.1 _, BarycentricSimplex.le_one _ _⟩
  continuous_toFun := ((continuous_apply _).comp (continuous_subtype_val.comp
    (simplexMap (m := 1) b).continuous)).subtype_mk _

theorem clock_simplexMap (b : Fin (m + 1) → Fin 2)
    (f : Fin (n + 1) → Fin (m + 1)) (x) :
    clock b (simplexMap f x) = clock (b ∘ f) x :=
  Subtype.ext (congrArg (fun y => (y x).val 1)
    (simplexMap_comp (k := 1) b f).symm)

theorem clock_real (b : Fin (n + 1) → Fin 2) (x) :
    (clock b x : ℝ) = ∑ i with b i = 1, x.val i :=
  FunOnFinite.linearMap_apply_apply ..

@[simp] theorem clock_zero (x : simplex n) : clock (fun _ => 0) x = 0 :=
  Subtype.ext ((clock_real _ x).trans (by simp))

@[simp] theorem clock_one (x : simplex n) : clock (fun _ => 1) x = 1 :=
  Subtype.ext ((clock_real _ x).trans (by simp [x.property.2]))

/-! ### Test category -/

/-- A space with a specified family of allowed simplices (a simplicial
subset of the singular set). -/
structure Test where
  space : TopCat.{0}
  K : SSet.{0}
  run : K ⟶ sing space
  inj (n : ℕ) : Function.Injective (run.app (Opposite.op ⦋n⦌))

namespace Test

instance : CoeSort Test (Type) := ⟨fun X => X.space⟩

variable (X : Test)

/-- Underlying continuous simplex. -/
abbrev eval (s : X.K _⦋n⦌) : C(simplex n, X) := X.run.app _ s

def OK (s : C(simplex n, X)) : Prop := s ∈ Set.range X.eval

theorem ok_eval (s : X.K _⦋n⦌) : X.OK (X.eval s) := ⟨s, rfl⟩

theorem eval_op (θ : ⦋n⦌ ⟶ ⦋m⦌) (s : X.K _⦋m⦌) :
    X.eval (X.K.map θ.op s) = (X.eval s).comp (simplexMap θ) :=
  ConcreteCategory.congr_hom (X.run.naturality θ.op) s

theorem eval_δ (j : Fin (n + 2)) (s : X.K _⦋n + 1⦌) :
    X.eval (X.K.δ j s) = (X.eval s).comp (face j) :=
  X.eval_op (SimplexCategory.δ j) s

structure Hom (X Y : Test) where
  map : C(X, Y)
  app : X.K ⟶ Y.K
  eval_app {n : ℕ} (s : X.K _⦋n⦌) : Y.eval (app.app _ s) = map.comp (X.eval s)

instance : Category Test where
  Hom := Hom
  id _ := ⟨.id _, 𝟙 _, fun _ => rfl⟩
  comp f g := ⟨g.map.comp f.map, f.app ≫ g.app, fun s =>
    (g.eval_app (f.app.app _ s)).trans (by rw [f.eval_app]; rfl)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {X} {Y Z : Test}

@[simp] theorem id_map : (𝟙 X : X ⟶ X).map = .id _ := rfl
@[simp] theorem id_app : (𝟙 X : X ⟶ X).app = 𝟙 _ := rfl
@[simp] theorem comp_map (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).map = g.map.comp f.map := rfl
@[simp] theorem comp_app (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).app = f.app ≫ g.app := rfl

@[ext] theorem Hom.ext {f g : X ⟶ Y} (h : f.map = g.map) : f = g := by
  have he : f.app = g.app := by
    apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro s
    exact Y.inj i.unop.len ((f.eval_app s).trans (by rw [h]; exact (g.eval_app s).symm))
  cases f
  cases g
  cases h; cases he; rfl

theorem Hom.ok (f : X ⟶ Y) {s : C(simplex n, X)} (hs : X.OK s) :
    Y.OK (f.map.comp s) := by
  obtain ⟨t, rfl⟩ := hs
  exact ⟨_, f.eval_app t⟩

def OK.lift {s : C(simplex n, X)} (h : X.OK s) : X.K _⦋n⦌ := h.choose

@[simp] theorem OK.eval_lift {s : C(simplex n, X)} (h : X.OK s) :
    X.eval h.lift = s := h.choose_spec

theorem OK.op {s : C(simplex m, X)} (h : X.OK s) (θ : ⦋n⦌ ⟶ ⦋m⦌) :
    X.OK (s.comp (simplexMap θ)) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨_, X.eval_op θ t⟩

/-- Construct a morphism given its action on simplices.
No naturality check is needed. -/
@[implicit_reducible]
def homMk (f : C(X, Y)) (a : ∀ n, X.K _⦋n⦌ → Y.K _⦋n⦌)
    (ha : ∀ n s, Y.eval (a n s) = f.comp (X.eval s)) : X ⟶ Y where
  map := f
  app :=
    { app := fun i => ↾(a i.unop.len)
      naturality := by
        intro i j θ
        apply ConcreteCategory.hom_ext
        intro s
        refine Y.inj j.unop.len ?_
        change Y.eval (a _ (X.K.map θ.unop.op s)) =
          Y.eval (Y.K.map θ.unop.op (a _ s))
        rw [ha, X.eval_op θ.unop, Y.eval_op θ.unop, ha]; rfl }
  eval_app := ha _

@[implicit_reducible]
def homOfOK (f : C(X, Y)) (h : ∀ n (s : X.K _⦋n⦌), Y.OK (f.comp (X.eval s))) :
    X ⟶ Y :=
  homMk f (fun n s => (h n s).lift) (fun n s => (h n s).eval_lift)

abbrev forget : Test ⥤ TopCat.{0} where
  obj X := X.space
  map f := TopCat.ofHom f.map
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev simplices : Test ⥤ SSet.{0} where
  obj X := X.K
  map f := f.app
  map_id _ := rfl
  map_comp _ _ := rfl

/-- All singular simplices. -/
abbrev all (Z : Type) [TopologicalSpace Z] : Test where
  space := TopCat.of Z
  K := sing Z
  run := 𝟙 _
  inj _ := Function.injective_id

@[simp]
theorem ok_all {Z : Type} [TopologicalSpace Z] (s : C(simplex n, Z)) :
    (all Z).OK s := ⟨s, rfl⟩

abbrev singular : TopCat.{0} ⥤ Test where
  obj Z := all Z
  map f :=
    { map := f.hom
      app := singMap f.hom
      eval_app := fun _ => rfl }
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

/-- The inclusion into all simplices. -/
abbrev incl (X : Test) : X ⟶ all X where
  map := .id _
  app := X.run
  eval_app _ := rfl

abbrev unit : 𝟭 Test ⟶ forget ⋙ singular where
  app X := incl X
  naturality _ _ _ := Hom.ext rfl

/-! ### Predicate constructor -/

structure Pred (Z : Type) [TopologicalSpace Z] where
  Ok : {n : ℕ} → C(simplex n, Z) → Prop
  op : ∀ {n m : ℕ} {s : C(simplex m, Z)}, Ok s → ∀ θ : ⦋n⦌ ⟶ ⦋m⦌, Ok (s.comp (simplexMap θ))

namespace Pred

variable {D E : Type} [TopologicalSpace D] [TopologicalSpace E]

@[implicit_reducible]
def test (p : Pred D) : Test where
  space := TopCat.of D
  K :=
    { obj := fun i => {s : C(simplex i.unop.len, D) // p.Ok s}
      map := fun θ => ↾fun s => ⟨_, p.op s.property θ.unop⟩
      map_id := fun _ => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext
        (ConcreteCategory.congr_hom ((sing D).map_id _) s.val)
      map_comp := fun θ ψ => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext
        (ConcreteCategory.congr_hom ((sing D).map_comp θ ψ) s.val) }
  run :=
    { app := fun _ => ↾Subtype.val
      naturality := fun _ _ _ => rfl }
  inj _ := Subtype.val_injective

@[simp]
theorem ok_test (p : Pred D) (s : C(simplex n, D)) : p.test.OK s ↔ p.Ok s := by
  constructor
  · rintro ⟨t, rfl⟩
    exact t.property
  · exact fun h => ⟨⟨s, h⟩, rfl⟩

@[implicit_reducible]
def hom (p : Pred D) (q : Pred E) (f : C(D, E))
    (h : ∀ ⦃n⦄ (s : C(simplex n, D)), p.Ok s → q.Ok (f.comp s)) :
    p.test ⟶ q.test :=
  homMk f (fun _ s => ⟨_, h s.val s.property⟩) (fun _ _ => rfl)

end Pred

/-! ### Subspaces -/

def In (X : Test) (U : Set X) (s : X.K _⦋n⦌) : Prop := ∀ x, X.eval s x ∈ U

variable {U V : Set X} {W : Set Y}

theorem In.mono {s : X.K _⦋n⦌} (h : X.In U s) (hu : U ⊆ V) :
    X.In V s :=
  fun x => hu (h x)

theorem In.op {s : X.K _⦋m⦌} (h : X.In U s) (θ : ⦋n⦌ ⟶ ⦋m⦌) :
    X.In U (X.K.map θ.op s) := by
  intro x
  rw [eval_op]
  exact h _

theorem In.map {s : X.K _⦋n⦌} (h : X.In U s)
    (f : X ⟶ Y) (hf : Set.MapsTo f.map U W) :
    Y.In W (f.app.app _ s) := by
  intro x
  rw [f.eval_app]
  exact hf (h x)

abbrev cmRestrict {D E : Type} [TopologicalSpace D] [TopologicalSpace E]
    (f : C(D, E)) (U : Set E) (h : ∀ x, f x ∈ U) : C(D, U) :=
  ⟨_, f.continuous.subtype_mk h⟩

abbrev cmVal {D : Type} [TopologicalSpace D] (U : Set D) : C(U, D) :=
  ⟨Subtype.val, continuous_subtype_val⟩

@[implicit_reducible]
def sub (X : Test) (U : Set X) : Test where
  space := TopCat.of U
  K :=
    { obj := fun i => {s : X.K.obj i // X.In U s}
      map := fun θ => ↾fun s => ⟨_, s.property.op θ.unop⟩
      map_id := fun _ => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext
        (ConcreteCategory.congr_hom (X.K.map_id _) s.val)
      map_comp := fun θ ψ => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext
        (ConcreteCategory.congr_hom (X.K.map_comp θ ψ) s.val) }
  run :=
    { app := fun _ => ↾fun s => cmRestrict (X.eval s.val) U s.property
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun s =>
        ContinuousMap.ext fun x => Subtype.ext (DFunLike.congr_fun (X.eval_op θ.unop s.val) x) }
  inj n := by
    intro s t e
    exact Subtype.ext (X.inj n (congrArg (cmVal U).comp e))

@[implicit_reducible]
def val (X : Test) (U : Set X) : X.sub U ⟶ X :=
  homMk (cmVal U) (fun _ s => s.val) (fun _ _ => rfl)

@[implicit_reducible]
def Hom.codRestrict (f : X ⟶ Y) (V : Set Y) (h : ∀ x, f.map x ∈ V) : X ⟶ Y.sub V :=
  homMk (cmRestrict f.map V h)
    (fun _ s => ⟨f.app.app _ s, by intro x; rw [f.eval_app]; exact h _⟩)
    (fun _ s => ContinuousMap.ext fun x =>
      Subtype.ext (DFunLike.congr_fun (f.eval_app s) x))

@[implicit_reducible]
def inclusion (h : U ⊆ V) : X.sub U ⟶ X.sub V :=
  (X.val U).codRestrict V (fun x => h x.property)

@[implicit_reducible]
def Hom.restrict (f : X ⟶ Y) (h : Set.MapsTo f.map U W) :
    X.sub U ⟶ Y.sub W :=
  (X.val U ≫ f).codRestrict W (fun x => h x.property)

theorem ok_sub (s : C(simplex n, U)) :
    (X.sub U).OK s ↔ X.OK ((cmVal U).comp s) := by
  refine ⟨(X.val U).ok, ?_⟩
  rintro ⟨t, e⟩
  exact ⟨⟨t, by intro x; rw [e]; exact (s x).property⟩,
    ContinuousMap.ext fun x => Subtype.ext (DFunLike.congr_fun e x)⟩

/-! ### Good local geometry -/

/-- Closed under restriction along rational affine maps (for subdivision). -/
def Subdivides (X : Test) : Prop :=
  ∀ ⦃m n : ℕ⦄ ⦃s : C(simplex m, X)⦄, X.OK s →
    ∀ v : Fin (n + 1) → simplex m, (∀ i, RatPt (v i)) → X.OK (s.comp (blend v))

theorem subdivides_all {Z : Type} [TopologicalSpace Z] : (all Z).Subdivides :=
  fun _ _ _ _ _ _ => ok_all _

theorem Subdivides.sub (h : X.Subdivides) (U : Set X) : (X.sub U).Subdivides :=
  fun _ _ _ hs v hv => (ok_sub _).mpr (h ((ok_sub _).mp hs) v hv)

/-- Admissible vertex. -/
def Has (X : Test) (x : X) : Prop := X.OK (ContinuousMap.const (simplex 0) x)

theorem Has.ok_const {x : X} (h : X.Has x) (n) :
    X.OK (ContinuousMap.const (simplex n) x) :=
  OK.op h (default : ⦋n⦌ ⟶ ⦋0⦌)

/-- A homotopy over which the prism construction works. -/
def Prism (X Y : Test) (F : C(unitInterval × X, Y)) : Prop :=
  ∀ ⦃n⦄ ⦃s : C(simplex n, X)⦄, X.OK s →
    ∀ b : Fin (n + 1) → Fin 2, Y.OK (F.comp ((clock b).prodMk s))

/-- The inclusion of `V` is null-homotopic in `U`, with homotopy
respecting test simplices, and the endpoint an admissible vertex. -/
def Contracts (X : Test) (V U : Set X) : Prop :=
  V ⊆ U ∧ ∃ (y : U) (F : C(unitInterval × V, U)), X.Has y ∧
    (∀ x : V, (F (0, x)).val = x.val) ∧ (∀ x : V, F (1, x) = y) ∧
    (X.sub V).Prism (X.sub U) F

/-- Local contractibility respecting test simplices. -/
def Local (X : Test) : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ V, IsOpen V ∧ x ∈ V ∧ X.Contracts V U

theorem local_all {Z : Type} [TopologicalSpace Z]
    (h : ∀ (x : Z) (U : Set Z), IsOpen U → x ∈ U →
      ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∃ (y : U) (F : C(unitInterval × V, U)),
          (∀ x : V, (F (0, x)).val = x.val) ∧ (∀ x : V, F (1, x) = y)) :
    (all Z).Local := by
  intro x U hu hx
  obtain ⟨V, hv, hxv, hvu, y, F, h0, h1⟩ := h x U hu hx
  exact ⟨V, hv, hxv, hvu, y, F, ok_all _, h0, h1,
    fun _ _ _ _ => (ok_sub _).mpr (ok_all _)⟩

theorem Local.all_of (h : X.Local) : (all X).Local := by
  apply local_all
  intro x U hu hx
  obtain ⟨V, hv, hxv, hvu, y, F, _, h0, h1, _⟩ := h x U hu hx
  exact ⟨V, hv, hxv, hvu, y, F, h0, h1⟩

theorem Local.dense (h : X.Local) : Dense {x | X.Has x} := by
  intro x
  refine mem_closure_iff.mpr fun U hu hx => ?_
  obtain ⟨_, _, _, _, y, _, hy, _⟩ := h x U hu hx
  exact ⟨y, y.property, hy⟩

open TopologicalSpace

structure Good (X : Test) : Prop where
  metrizable : MetrizableSpace X
  local_test : X.Local
  subdivides : X.Subdivides

theorem Good.all_of (h : X.Good) : (all X).Good :=
  ⟨h.metrizable, h.local_test.all_of, subdivides_all⟩

/-! ### Cochains -/

abbrev cochain (X : Test) (A : Type) [AddCommGroup A] := SS.cochain A X.K

abbrev pull (A : Type) [AddCommGroup A] (f : X ⟶ Y) :
    Y.cochain A ⟶ₖ X.cochain A :=
  SS.pull A f.app

variable {A : Type} [AddCommGroup A] {i : ℤ}

theorem pull_id : pull A (𝟙 X) = .id _ := SS.pull_id

theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull A (f ≫ g) = (pull A f).comp (pull A g) :=
  SS.pull_comp _ _

theorem Hom.injective_app (f : X ⟶ Y) (hf : Function.Injective f.map) (n) :
    Function.Injective (f.app.app (Opposite.op ⦋n⦌)) := by
  intro s t e
  have he := (f.eval_app s).symm.trans ((congrArg Y.eval e).trans (f.eval_app t))
  exact X.inj n (ContinuousMap.ext fun x => hf (DFunLike.congr_fun he x))

theorem pull_surjective (f : X ⟶ Y) (hf : Function.Injective f.map) :
    Function.Surjective ((pull A f).f i) := by
  cases i with
  | ofNat n => exact (f.injective_app hf n).surjective_comp_right (γ := A)
  | negSucc _ => exact fun _ => ⟨0, Subsingleton.elim _ _⟩

/-- Restrict to simplices with image in `U`. -/
abbrev res (U : Set X) : X.cochain A ⟶ₖ (X.sub U).cochain A :=
  pull A (X.val U)

theorem res_surjective : Function.Surjective ((res (A := A) U).f i) :=
  pull_surjective _ Subtype.val_injective

theorem res_pull (f : X ⟶ Y) (h : Set.MapsTo f.map U W) :
    (res U).comp (pull A f) = (pull A (f.restrict h)).comp (res W) := by
  unfold res
  rw [← pull_comp, ← pull_comp]; rfl

theorem pull_inclusion_res (h : U ⊆ V) :
    (pull A (inclusion h)).comp (res V) = res U :=
  (pull_comp _ _).symm

theorem res_eq_mono {c d : (X.cochain A).E i}
    (e : (res V).f i c = (res V).f i d) (h : U ⊆ V) :
    (res U).f i c = (res U).f i d := by
  rw [← pull_inclusion_res h]
  exact congrArg ((pull A (inclusion h)).f i) e

theorem res_zero_mono {c : (X.cochain A).E i} (e : (res V).f i c = 0) (h : U ⊆ V) :
    (res U).f i c = 0 := by
  rw [← pull_inclusion_res h]
  exact (congrArg _ e).trans (map_zero ((pull A (inclusion h)).f i))

theorem res_eq_iff (n : ℕ) (h : (n : ℤ) = i) (c d : (X.cochain A).E i) :
    (res U).f i c = (res U).f i d ↔
      ∀ s : X.K _⦋n⦌, X.In U s → SS.eval n h c s = SS.eval n h d s := by
  subst i
  exact ⟨fun e s hs => congrFun e ⟨s, hs⟩, fun e => funext fun s => e s.val s.property⟩

theorem res_zero_iff (n : ℕ) (h : (n : ℤ) = i) (c : (X.cochain A).E i) :
    (res U).f i c = 0 ↔
      ∀ s : X.K _⦋n⦌, X.In U s → SS.eval n h c s = 0 := by
  simpa using res_eq_iff (U := U) n h c 0

theorem res_univ_injective :
    Function.Injective ((res (X := X) (A := A) Set.univ).f i) := by
  intro c d e
  cases i with
  | ofNat n => exact funext fun s => (res_eq_iff n rfl c d).mp e s (fun _ => trivial)
  | negSucc _ => exact Subsingleton.elim _ _

end Test

end OAI.NumberTheory.Transcendence.Betti
